# Explicit positive density for Collatz convergence at $1/2^{2^{2^{87}}}$

Kenny Lau proved, and [Axiom Math formalized](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42), that a positive proportion of integers reach $1$ in logarithmic time under the Collatz map, with the explicit constant $1/2^{2^{2^{163}}}$. This project improves the constant for target $1$ to $1/2^{2^{2^{87}}}$, with no hypotheses. We prove that for every $N$, at least

$$\left\lfloor N/2^{2^{2^{87}}}\right\rfloor$$

of the odd $n<N$ reach $1$ within $\lfloor 10.46\log n\rfloor$ Collatz steps and within $\lfloor 3.4881\log n\rfloor$ accelerated Collatz steps. The step bounds and the counting convention are Lau's. The ordinary clock alone follows. The argument is Theorem thm:k87 of the companion paper *An improved explicit positive-density theorem for the Collatz problem* (Rahil Banthia), with the window estimate of its Section 9.

## Contribution

Lau's chain propagates a 3-adic density backward along Syracuse trajectories and needs a seed: an odd number in a prescribed residue class modulo $3^q$ that reaches $1$. The conductor $q$ and the seed height set the tower exponent; in Lau's chain $q\approx 2^{162}$.

As in the [$1/2^{2^{2^{116}}}$ package](https://github.com/anotb/collatz-density-116/tree/501d4ec4adde02e97df3195695ce84460321a9c8), the chain runs at fixed binary time with the schedule row B, which lowers the conductor to $q\approx 2^{121.58}$, and the seed is the multi-step backward seed of the [$1/2^{2^{2^{156}}}$ package](https://github.com/anotb/collatz-density-156) at that conductor. The seed construction is taken from §7 of [Cinna Davis's notes](https://github.com/1337isnot1337/collatz/blob/4cb67ce4ef9c614cda1f5d560f67f852877a957f/research/lau-density-constants.md). A Fourier covering argument on $\mathbb{Z}/3^n$ shows every residue class is reached once each window sum of $e(a2^x/3^t)$ of length $L=2\cdot3^\ell$ is at most $L/81$.

The new part is a proof of that window bound at a much smaller height. Write $X=3^b$ and $N=\lfloor(T-2)/b\rfloor$ with $T=q+2^{120}$. For $3b+12\le\ell$, $b\ge2^{69}$, $N<2^{38}$ and $b\ge1176N^2$, every window sum with $3\nmid a$ and $3\le t<T$ is at most $L/81$. The proof is classical and explicit:

- A shift average reduces each window to double sums $\sum_{y,z\le X}e(\sum_j\xi_jy^jz^j)$ whose denominators come from clearing $n!$ in the binomial expansion of $(2^{2\cdot3^{b-1}})^{yz}$.
- Hölder's inequality and an exact rational Fourier operator bound give Korobov's double-sum inequality $|S|^{k^2}\le X^{2k(k-1)}J_{k,n}(X)\prod_jB_j$.
- The Vinogradov mean value $J_{k,n}$ is bounded by the Linnik–Karatsuba $p$-adic recurrence: a lifting lemma proved with Newton's identities in $\mathbb{Z}/p^n$, a prime from Bertrand's postulate, and an iteration with real exponents.
- Keeping the axes between $n/3$ and $n/2$ saves $X^{n^2/12-2n}$, which gives $|S|\le X^2/82$ at $k=4n^2$.

Conductors $t\le40\ell$ use the elementary 3-adic van der Corput schedule of the earlier packages. Bertrand's postulate, from Mathlib, is the only outside number-theoretic input. With $\ell=5\cdot2^{84}$ and $b=\lfloor(\ell-12)/3\rfloor$ we get $N=164823664951$ and $\lfloor b/N^2\rfloor=1186$. The seed is below $2^{2^{2^{87}-2}}$, which gives the density $1/2^{2^{2^{87}}}$.

## Read the proof

- [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean): the two statements, Lau's definitions and the proof entry point.
- [Level/KorobovProof/Target.lean](Level/KorobovProof/Target.lean): the uniform window theorem `windowBound_uniform`, `density_87` and `density_87_collatz`. It also proves `density_90`, which the Challenge does not use.
- [Phase.lean](Level/KorobovProof/Phase.lean), [OpBound.lean](Level/KorobovProof/OpBound.lean) and [Fourier1.lean](Level/KorobovProof/Fourier1.lean): additive characters, orthogonality, Plancherel and the rational Fourier operator bounds.
- [Tuples.lean](Level/KorobovProof/Tuples.lean), [Holder.lean](Level/KorobovProof/Holder.lean) and [Moment.lean](Level/KorobovProof/Moment.lean): the Hölder steps and Korobov's double-sum inequality `double_sum_bound`.
- [Denom.lean](Level/KorobovProof/Denom.lean) and [Shift.lean](Level/KorobovProof/Shift.lean): factorial clearing, the reduced denominators and the shift average `window_le_of_dsum`.
- [Counts.lean](Level/KorobovProof/Counts.lean), [Lifting.lean](Level/KorobovProof/Lifting.lean), [Grid.lean](Level/KorobovProof/Grid.lean), [Step.lean](Level/KorobovProof/Step.lean) and [Iter.lean](Level/KorobovProof/Iter.lean): the mean-value recurrence, from the lifting lemma and grid Parseval to the one-step count with a Bertrand prime and its iteration.
- [Gain.lean](Level/KorobovProof/Gain.lean) and [Sharp.lean](Level/KorobovProof/Sharp.lean): the Fourier gain (half-range and middle axes), the bound $|S|\le X^2/82$ and the high-conductor window.
- [Level/FixedTime/](Level/FixedTime): the fixed-binary-time chain, the budget certificate evaluated with `decide +kernel`, the seed at a general conductor ([Seed.lean](Level/FixedTime/Seed.lean)) and the assembly from a seed to the density ([Main.lean](Level/FixedTime/Main.lean)), from the $1/2^{2^{2^{116}}}$ package. [Korobov.lean](Level/FixedTime/Korobov.lean) there holds the earlier conditional route; the Challenge does not use its hypothesis.
- [Level/FormA/](Level/FormA), [Level/Param.lean](Level/Param.lean) and [Level/clock_mninternal.lean](Level/clock_mninternal.lean): the covering theorem, the van der Corput levels and Lau's final count with a multi-step seed of parametric height, from the $1/2^{2^{2^{156}}}$ package.
- [NOTICE](NOTICE) and [provenance/upstream-files.json](provenance/upstream-files.json): the 1039 unchanged upstream files and what was added.
- [Project metadata](formalization.yaml): sources, authorship and tool use.

## Build

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

`lake comparator` needs Linux and [bubblewrap](https://github.com/containers/bubblewrap). `python scripts/check_upstream.py` checks the vendored files against the upstream commit.

Rahil Banthia, with assistance from Anthropic's Claude (via Claude Code), OpenAI's GPT (via Codex) and Google's Gemini (via Antigravity). [Apache-2.0](LICENSE); upstream credit and license are preserved in [NOTICE](NOTICE).
