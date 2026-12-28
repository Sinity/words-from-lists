# Rotation at every stopping time in permutation Penney games

[Paper](rotation-race.pdf) · [LaTeX source](rotation-race.tex) · [Exact verifier](check.py)

Watch independent draws from a continuous distribution and compare the ranks of the last *k* observations. One player chooses an order pattern. The second player moves its last rank to the front. For example, 132 becomes 213.

**Even when told exactly when the race ended, bet on the second player** if the game lasted longer than one window. The players tie in probability on the first window. For *k* ≥ 3 the smallest conditional advantage over all starting patterns is 1/(4*k*) + O(1/*k*²), uniformly over all later stopping times.

[Elizalde and Lin](https://doi.org/10.46298/dmtcs.16361) proposed rotation. [Choudhury](https://arxiv.org/abs/2611.28063) proved its overall advantage and asked in Question 7.1 whether it holds at each stopping time. [Codex and Zakharov](https://isitsolved.com/journal/2611.00128/the-minimum-rotation-advantage-in-permutation-penney-games) obtained the overall first-order asymptotic. The paper proves both comparisons at each time. Finding an optimal response to every starting pattern remains a separate problem.

## Checking the argument

Run `python3 -I check.py` with Python 3.9 or later. No third-party dependencies are needed.

* For lengths three and four the program computes signed counts by the ranks at the start of the permutation. By horizons 10 and 11 respectively every entry is nonnegative and some entry is positive. Section 4 proves that this persists.
* For lengths five through seven it checks the upper bound on losses by exact rational arithmetic for all starting patterns. It also checks the geometric estimate used from length eight on.
* The probability argument, propagation to unbounded horizons and uniform asymptotic are written proofs. There is no Lean formalization.

Compile `rotation-race.tex` with pdfLaTeX twice to resolve references. OpenAI Codex agents under Sinity’s direction developed the proof, code and paper and carried out a separate proof review. No independent human review or claim of priority. The repository’s Apache 2.0 licence applies, and the paper is also available under CC BY 4.0.
