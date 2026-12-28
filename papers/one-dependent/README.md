# Finite memory under one-dependence and its loss under every merger

> This paper is now part of [*How much memory does a one-dependent sequence need?*](https://github.com/Sinity/determinantal-entropy/tree/master/one-dependent), Theorems 6 and 7. The files here stay as they were.

[Paper](one-dependent.pdf) · [LaTeX source](one-dependent.tex) · [Exact checks](check.py)

Leave one letter unread and everything before it is independent of everything after it. Read that letter and a long history can matter for prediction. In the example on page 3, the last three letters suffice, and **BA** is the only two-letter ending that can still leave earlier information relevant. Merge any two of the three letters and no finite length suffices.

* **Minimum alphabet.** Three symbols suffice for every positive finite Markov order *k* under stationary one-dependence. The construction has Hankel rank *k* + 1. [Matúš, Lemma 2](https://www.numdam.org/item/AIHPB_1998__34_4_407_0/) gives the binary exclusion.
* **Every merger.** For each rank *n* ≥ 3 and *D* = *n*(*n* − 1)/2 we attain order *D* on *D* + *n* letters. Every map identifying some letters while retaining at least two symbols gives infinite order for the same process. The conditional edge probabilities can be rational, positive and arbitrarily close to uniform. For *n* ≥ 4 all letter matrices can have rank two.

[Béal et al.](https://arxiv.org/abs/2604.11212v2) give the binomial upper bound and ternary sharpness for general sofic measures. Whether three letters suffice for the joint conditions even at rank four and order six remains unresolved here.

## Reproduction

Run `python3 -IB check.py` with Python 3.9 or later. No third-party packages are needed. The program uses fractions to construct the examples and integers to check matrix products, observed conditional probabilities, Hankel minors and run determinants. A product of rank one stays of rank at most one under extension, so the search stops on that branch.

| Example | Exact checks |
|---|---|
| Two states, three letters | Order one and all three binary mergers |
| Three states, three letters | All 27 triples, the BA discrepancy, three lag covariances and all three mergers |
| Ternary shifts for orders 1 through 5 | Rank *k* + 1 and all 2^(*k* − 1) surviving contexts, with an independent indicator as a control |
| Ranks three and four, six and ten letters | Orders three and six, relative conditional error below 20%, all 56 and 1,012 possible merged classes respectively, all ten rank-four-example letters of rank two |

Run pdfLaTeX three times on `one-dependent.tex` to resolve references. The general theorems have written proofs. There is no Lean formalization here. The exact examples do not establish the universal statements.

AI systems under Sinity’s direction developed the proofs, text and programs and conducted separate proof review. No independent human review or claim of priority. The repository’s Apache 2.0 licence applies, with the paper additionally available under CC BY 4.0.
