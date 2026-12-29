# What does a random word or permutation contain?

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](random-words.pdf) · [LaTeX](random-words.tex) · [Programs](programs/)

The paper treats four questions from MathOverflow. Its sections can be read independently.

- **Powers in a random word** (Section 2, [question 166303](https://mathoverflow.net/questions/166303)). Squares, cubes and higher powers are blocks that occur two, three or more times in a row. The paper gives all covariances of their numbers in a random word over *q* letters. The variance of each number is at most (*q* + 1)/(*q* − 1) times its mean. So the covariances are not small compared to the means, but they are small compared to their squares if the means are large.
- **Words without a repeated pair** (Section 3, [question 181224](https://mathoverflow.net/questions/181224)). In how many words over *n* letters does no block of two or more letters occur twice? The number is 2*n*(*n*!)^*n* (1 + √π/(6√*n*) + O(1/*n*)). There is also an exact formula. It gives the values for *n* ≤ 14 in [`values.txt`](programs/values.txt).
- **Longest increasing subsequences** (Section 4, [question 510595](https://mathoverflow.net/questions/510595)). A random permutation of *n* numbers has at least e^(*c*√*n*) of them with probability at least 1 − e^(−*c*√*n*). For the mean such a bound [was known](https://lefttosolve.com/p/mo-510595). For large *n* the mean is less than e^(0.656√*n*).
- **Alternating sets** (Section 5, [question 375868](https://mathoverflow.net/questions/375868)). A set of numbers is alternating if its consecutive elements have different parity. The number of alternating sets that a random permutation maps to alternating sets is odd with a probability that tends to 0.5805…, not to ½.

It is open whether the logarithm of the number of longest increasing subsequences, divided by √*n*, converges.

## Proof status

**All theorems have written proofs. There is no Lean proof.** One numerical bound in the proof of Theorem 4.2 is computed by `longest.py` in integer arithmetic. The other programs are tests. A separate AI session of the same model family derived every proof in Sections 2 to 5 again and tested the results with programs of its own. It confirmed the exact values for *n* ≤ 13, but not the one for *n* = 14. There was no human review, and we make no claim of priority.

## Reproduce

With Python 3.10 or later and no packages:

```sh
cd programs
for p in powers pairs longest alternating; do python3 -I -B $p.py; done    # about 15 seconds
g++ -O2 -o count count.cpp && python3 values.py 2 8                        # exact values for n = 2 to 8
```

To typeset the paper, run `pdflatex random-words.tex` three times in its folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
