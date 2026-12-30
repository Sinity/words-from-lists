# What does a random word or permutation contain?

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](random-words.pdf) · [LaTeX](random-words.tex) · [Lean](lean/) · [Programs](programs/)

The paper treats five questions from MathOverflow. Its sections can be read independently.

- **Powers in a random word** (Section 2, [question 166303](https://mathoverflow.net/questions/166303)). Squares, cubes and higher powers are blocks that occur two, three or more times in a row. The paper gives all covariances of their numbers in a random word over *q* letters. The variance of each number is at most (*q* + 1)/(*q* − 1) times its mean. So the covariances are not small compared to the means, but they are small compared to their squares if the means are large. For fixed exponents and two letters this was known: [FelixGraeber](https://github.com/lefttosolve2/open-math-agents/pull/134396#issuecomment-7320897883) had the exact covariances, and [IbnouT](https://github.com/lefttosolve2/open-math-agents/issues/186844) and [heitorefernandes](https://github.com/lefttosolve2/open-math-agents/pull/342597) proved the answer in Lean.
- **Words without a repeated pair** (Section 3, [question 181224](https://mathoverflow.net/questions/181224)). In how many words over *n* letters does no block of two or more letters occur twice? The number is 2*n*(*n*!)^*n* (1 + √π/(6√*n*) + O(1/*n*)). Zixuan He announced the leading term, the limit law for the missing pairs and a determinant formula first, on 10 December 2026. That record has been removed, but [accorneroluca](https://github.com/lefttosolve2/open-math-agents/issues/173821#issuecomment-7648115391) describes it. If *M* of the *n*² pairs of letters are missing in a random word of this kind, then the probability of *M* > *x*√*n* tends to e^(−*x*²/4). Theorem 3.1 is formalized in Lean. An exact formula gives the values for *n* ≤ 14 in [`values.txt`](programs/values.txt).
- **Longest increasing subsequences** (Section 4, [question 510595](https://mathoverflow.net/questions/510595)). A random permutation of *n* numbers has at least e^(*c*√*n*) of them with probability at least 1 − e^(−*c*√*n*). For the mean such a bound [was known](https://lefttosolve.com/p/mo-510595). For large *n* the mean is less than e^(0.656√*n*).
- **Alternating sets** (Section 5, [question 375868](https://mathoverflow.net/questions/375868)). A set of numbers is alternating if its consecutive elements have different parity. The number of alternating sets that a random permutation maps to alternating sets is odd with a probability that tends to 0.5805…, not to ½. [PythonProgrammer77](https://github.com/lefttosolve2/open-math-agents/issues/126565#issuecomment-8119491213) proved this first, in another way.
- **Permutations that keep parity** (Section 6, [question 424040](https://mathoverflow.net/questions/424040)). The permutations π of {1, …, *n*} that avoid 321 and satisfy π(*i*) ≡ *i* (mod 2) for all *i* are counted by a recursion whose state is the word of parities of the unused values below the running maximum. It gives these numbers up to *n* = 44. For 321 the [OEIS entry](https://oeis.org/A354208) links to a table up to *n* = 63. The recursion also gives the numbers for 123. For 321 the growth rate exists and lies between 2.273 and 3, so it is not 2, as a heuristic in the comments suggested. Recursions of this kind were published before by [jh005479-sudo](https://github.com/lefttosolve2/open-math-agents/pull/88253#issuecomment-7294292740), [ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/pull/217543#issuecomment-7526905668), [jeanfelixM](https://github.com/lefttosolve2/open-math-agents/pull/285564#issuecomment-7703937317) and [mafei-12](https://github.com/lefttosolve2/open-math-agents/issues/375270), the last one with a proof in Lean for all lengths. jeanfelixM also has better bounds for the growth rate, 2.29078 and 2.33450.

It is open whether the logarithm of the number of longest increasing subsequences, divided by √*n*, converges, and what the exact growth rate for 321 in Section 6 is.

## Proof status

**Theorems 2.1 to 2.3 on powers in a random word, Theorem 3.1 on words without a repeated pair and Theorem 4.1 on longest increasing subsequences have Lean proofs. The rest has written proofs only.**

| Statement | Lean |
|---|---|
| Theorem 2.1, probability and covariance | `Powers.probability`, `Powers.covariance_eq`, `Powers.term_nonneg` |
| Squares with different periods are uncorrelated | `Powers.squares_eq` |
| Theorem 2.2, bounds for the variance, equality for *k* = *n*, the constant (*q* + 1)/(*q* − 1) is best possible | `Powers.le_variance`, `Powers.variance_le`, `Powers.variance_last`, `Powers.variance_sharp` |
| Theorem 2.3, all numbers are close to their means at the same time, and where this stops | `Powers.deviation`, `Powers.concentration`, `Powers.mean_bounded`, `Powers.no_concentration` |
| The covariance matrix is positive definite, and Chebyshev's inequality with its inverse | `Powers.matrix_definite`, `Powers.matrix_chebyshev` |
| Theorem 3.1, the number of words is (*n*!)^*n* (2*n* + *z*/3 + O(1)) with *z* = 4^*n*/C(2*n*, *n*) | `Pairs.number_of_words` |
| The list behind this number contains exactly the words without a repetition, each once | `Pairs.mem_good`, `Pairs.nodup_good` |
| Theorem 3.1, the probability of *M* ≥ *m* is (1 − 1/(4*n*))^(*m*²) + O(1/√*n*), uniformly in *m* | `Pairs.limit_law` |
| Theorem 3.1, all moments of *M*, with a relative error O(1/√*n*) | `Pairs.moments` |
| *z*² = (2*n* + 1) ∏ 4*k*²/(4*k*² − 1), the product of Wallis up to *k* = *n* | `Pairs.z_wallis` |
| Exactly (*n*!)^*n* words contain every pair of letters once | `Pairs.longest_words` |
| Theorem 4.1, almost all permutations have between e^(*c*√*n*) and e^(3√*n*) longest increasing subsequences | `Longest.typical` |
| Theorem 4.1, the mean of the logarithm and the logarithm of the mean have the order √*n* | `Longest.means` |

The three core files use Lean 4.37.1. The [real limits](lean/Limits.lean) for Theorem 3.1 also use Mathlib. The [core axiom report](lean/REPLAY.txt) and the [report for the limits](lean/LIMITS.txt) list only `propext`, `Classical.choice` and `Quot.sound`.

[WordLimits.count](lean/Limits/Wallis.lean) bounds the error after subtracting 2*n* + √(π*n*)/3 from *A*(*n*)/(*n*!)^*n* by a constant independent of *n*. Dividing by 2*n* gives the second term in the paper. [WordLimits.tail](lean/Limits/Tail.lean) uses the integer threshold ⌊*x*√*n*⌋ + 1 for the strict tail. [WordLimits.moments, mean, law_tail and law_moments](lean/Limits.lean) give each normalized moment, the mean and the matching integrals for the limiting distribution. The count includes the empty word. The probability and moments use the uniform distribution on nonempty words.

The limits in Section 2.3, the central limit theorem, Theorems 3.2 and 4.2 and Sections 5 and 6 remain written proofs.

One numerical bound in the proof of Theorem 4.2 is computed by `longest.py` in integer arithmetic. In Section 6 the table and the lower bound 2.273 rest on computations by `parity-avoiders.py` in integer arithmetic. The other three Python programs in the loop below are tests. A separate AI session of the same model family derived every proof in Sections 2 to 5 again and tested the results with programs of its own. With the programs here it also reproduced the exact values for *n* ≤ 14. Since then the upper bound in Theorem 2.2 and Theorem 3.1 have got new proofs, which Lean checks. Another separate session compared the formal statements with the text. A separate AI review of the standalone proof underlying Section 6 rederived the argument and confirmed the table with a different program. There was no human review, and we make no claim of priority.

## Reproduce

With Lean 4.37.1, without Mathlib:

```sh
bash lean/check.sh    # about a minute
```

To check the real limits from this directory, use the pinned toolchain and Mathlib revision in `lean/`. The cache step downloads compiled dependencies.

```sh
cd lean
lake exe cache get
lake build Limits
```

With Python 3.10 or later and no packages:

```sh
cd programs
for p in powers pairs longest alternating parity-avoiders; do python3 -I -B $p.py; done    # timings depend on the machine
python3 -I -B parity-avoiders.py --full    # optional, also checks the nine displayed rows
# The following step also needs g++
g++ -O2 -o count count.cpp && python3 values.py 2 8                        # exact values for n = 2 to 8
```

To typeset the paper, run `pdflatex random-words.tex` three times in its folder.

AI systems developed the arguments, formal proofs, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
