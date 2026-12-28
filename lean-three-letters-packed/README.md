# Square-free words from three-letter lists, packed Lean source

This is the Lean proof in [`lean-three-letters`](https://github.com/Sinity/words-from-lists/tree/25e4be2391659b4789054caed634584e40761c3d/lean-three-letters) of Sinity/words-from-lists with its large files compressed: 17.5 MB in place of 446 MB. The theorems, the modules and the build order are the same.

A word is square-free if no block stands twice in a row.

- `OMA.solution`: if every position has a list of three letters, at least as many square-free words can be formed from the lists as from one fixed alphabet of three letters.
- `SquareFreeLists.adaptive`: this also holds if each list may depend on the letters chosen before it.

[Check.lean](Check.lean) states the first theorem again from its definitions. It prints the axioms of that statement, of the two theorems and of four corollaries on rigidity and on colourings of cycles. [CheckPathsDeleted.lean](CheckPathsDeleted.lean) has three more on graphs.

## Check the proof

You need git, Python 3 and [elan](https://github.com/leanprover/elan), which installs Lean 4.37.1 from `lean-toolchain`. In this directory:

```sh
lake exe cache get      # Mathlib, already compiled
python3 build.py -j 4   # the proof, then Check.lean
lake build              # the three theorems on graphs
```

The seven axiom lists at the end of the second command must each be `[propext, Classical.choice, Quot.sound]`. The `sorry` warnings come from `Challenge.lean` and `PathsDeletedChallenge.lean`, which hold statements without proofs. After an interruption, run the same command again. Lake keeps the finished modules.

Measured on 4 cores at 2.1 GHz with 16 GB of memory:

| | |
| --- | --- |
| time | 1 h 54 min for `build.py -j 4`, 4 h 28 min of processor time, without the downloads |
| memory | 4.4 GB for the largest Lean process, 9 GB for everything together |
| disk | 13 GB: 7.9 GB Mathlib and other packages, 0.8 GB this proof, 0.5 GB download cache, 3.4 GB Lean |

## How it is packed

120 of the 303 files keep their import lines and then have a single command, `unpack n "…"`. The string holds the rest of the original file, *n* bytes, compressed with LZMA and written in base 85. [Unpack.lean](Unpack.lean) decodes the text and passes it to Lean command by command, which takes half a minute for the largest file and about two seconds or less for most. The kernel checks every declaration as usual, so a decoding error cannot make a false theorem pass. Line numbers in messages refer to the decoded text.

## Compare with the original source

```sh
git clone https://github.com/Sinity/words-from-lists ../original
git -C ../original checkout 25e4be2391659b4789054caed634584e40761c3d
python3 -I pack.py --check . ../original/lean-three-letters
```

This decodes all 303 files, compares them byte by byte with the original and lists the three files that exist only here. `python3 -I pack.py ../original/lean-three-letters ../new` makes a packed copy from the original.
