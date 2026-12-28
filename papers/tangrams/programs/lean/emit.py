"""Writes the numbers `data` of FourLetters.lean from cycles.txt, as Lean text. Run: python3 emit.py"""
from pathlib import Path
code = {}
for line in Path(__file__).resolve().parents[1].joinpath('cycles.txt').read_text().splitlines():
    a, b, *parts = line.split()
    p = len(parts); n = sum(map(len, parts))
    ds = [p, n-1, *(len(x) for x in parts[:-1]), len(a), *map(int, a+b)]
    assert all(0 <= d < 16 for d in ds)
    code[''.join(parts)] = sum(d << 4*i for i, d in enumerate(ds))
def canon(w):
    m = {}
    return ''.join(m.setdefault(x, '0123x'[len(m)]) for x in w)
def even(w): return all(w.count(x) % 2 == 0 for x in set(w))
data = []
def go(u):
    for x in '0123'[:len(set(u))+1]:
        v = u+x
        j = next((j for j in range(len(v)-2, -1, -2) if even(v[j:])), None)
        if j is None: data.append(0); go(v)
        else: data.append(code[canon(v[j:])])
go('')
size = 250
blocks = [data[i:i+size] for i in range(0, len(data), size)]
for i, b in enumerate(blocks):
    print(f"def data{i} : List Nat := [")
    line = "  "
    for j, c in enumerate(b):
        t = str(c) + (", " if j < len(b)-1 else "]")
        if len(line)+len(t) > 118: print(line.rstrip()); line = "  "
        line += t
    print(line)
print("def data : List Nat :=\n  " + " ++ ".join(f"(data{i}" if i < len(blocks)-1 else f"data{i}" for i in range(len(blocks))) + ")"*(len(blocks)-1))
