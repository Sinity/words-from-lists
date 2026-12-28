"""Pack a Lean project: large modules keep their header and store the body as `unpack n "..."`.

python3 pack.py SOURCE TARGET          write the packed project
python3 pack.py --check TARGET SOURCE  decode every module and compare it with the original bytes

The target also gets Unpack.lean, this program and an entry for Unpack at the end of lakefile.toml.
"""
import base64, lzma, re, shutil, sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
LIMIT = 40_000
HEADER = re.compile(rb'(?:module\n\n)?(?:(?:public |meta |all )*import [^\n]*\n|\n)*')
PACKED = re.compile(rb'public meta import Unpack\nunpack (\d+) "([^"]*)"\n\Z')
STD = bytes(range(33, 118))
OURS = STD.replace(b'"', b'w').replace(b'\\', b'x')
LIBRARY = b'\n[[lean_lib]]\nname = "Unpack"\n'
OPTIONS = [dict(lc=3, lp=0, pb=0), dict(lc=0, lp=2, pb=2), dict(lc=4, lp=0, pb=0), dict(lc=2, lp=0, pb=0)]

def compress(b):
    best = None
    for o in OPTIONS:
        f = [dict(id=lzma.FILTER_LZMA1, preset=9, dict_size=1 << 26, nice_len=273, mode=lzma.MODE_NORMAL, mf=lzma.MF_BT4, depth=200, **o)]
        d = bytes([(o['pb'] * 5 + o['lp']) * 9 + o['lc']]) + lzma.compress(b, lzma.FORMAT_RAW, filters=f)
        if best is None or len(d) < len(best): best = d
    return best

def encode(d):
    d += bytes(-len(d) % 4)
    # Python writes four zero bytes as z, which the decoder in Lean does not know
    t = b''.join(b'!!!!!' if c == b'z' else c for c in re.findall(rb'z|[^z]{5}', base64.a85encode(d)))
    return t.translate(bytes.maketrans(STD, OURS))

def decode(size, t):
    d = base64.a85decode(t.translate(bytes.maketrans(b'wx', b'"\\')))
    p = d[0]
    f = [dict(id=lzma.FILTER_LZMA1, dict_size=1 << 26, lc=p % 9, lp=p // 9 % 5, pb=p // 45)]
    return lzma.LZMADecompressor(lzma.FORMAT_RAW, filters=f).decompress(d[1:], size)

def original(b):
    if b.endswith(LIBRARY): return b[:-len(LIBRARY)]
    m = PACKED.search(b)
    return b if m is None else b[:m.start()] + decode(int(m[1]), m[2])

def pack(paths):
    source, target = paths
    b = source.read_bytes()
    target.parent.mkdir(parents=True, exist_ok=True)
    if source.suffix == '.lean' and len(b) > LIMIT and b.startswith(b'module\n'):
        cut = HEADER.match(b).end()
        body = b[cut:]
        new = b[:cut] + b'public meta import Unpack\nunpack %d "%s"\n' % (len(body), encode(compress(body)))
        assert original(new) == b, source
        if len(new) < len(b): b = new
    if source.name == 'lakefile.toml': b += LIBRARY
    target.write_bytes(b)
    return len(b)

def files(root):
    return [p for p in sorted(root.rglob('*')) if p.is_file() and not any(x.startswith('.') for x in p.relative_to(root).parts)]

if __name__ == '__main__':
    if sys.argv[1] == '--check':
        packed, source = map(Path, sys.argv[2:4])
        if not files(source): sys.exit(f'no files in {source}')
        for p in files(source):
            assert original((packed / p.relative_to(source)).read_bytes()) == p.read_bytes(), p
        print('all', len(files(source)), 'files decode to the original bytes')
        print('only in', packed, *[p.relative_to(packed) for p in files(packed) if not (source / p.relative_to(packed)).exists()])
    else:
        source, target = map(Path, sys.argv[1:3])
        jobs = [(p, target / p.relative_to(source)) for p in files(source)]
        with ProcessPoolExecutor(6) as pool: print('bytes', sum(pool.map(pack, jobs)))
        for name in ['Unpack.lean', 'pack.py']: shutil.copy(Path(__file__).resolve().parent / name, target / name)
