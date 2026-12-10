# Explicit positive density for Collatz convergence at $1/2^{2^{2^{116}}}$

Kenny Lau proved, and [Axiom Math formalized](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42), that a positive proportion of integers reach $1$ in logarithmic time under the Collatz map, with the explicit constant $1/2^{2^{2^{163}}}$. This project improves the constant for target $1$ to $1/2^{2^{2^{116}}}$, with no hypotheses. We prove that for every $N$, at least

$$\left\lfloor N/2^{2^{2^{116}}}\right\rfloor$$

of the odd $n<N$ reach $1$ within $\lfloor 10.46\log n\rfloor$ Collatz steps and within $\lfloor 3.4881\log n\rfloor$ accelerated Collatz steps. The step bounds and the counting convention are Lau's. The ordinary clock alone follows. Two further theorems improve the constant to $1/2^{2^{2^{90}}}$, for both clocks and for the ordinary clock, assuming Korobov's 1972 bound for the sums $\sum_{x<P}e(a2^x/3^\alpha)$, stated in the Challenge as the hypothesis `KorobovThm4Base2`. The argument is written up in the companion paper *An improved explicit positive-density theorem for the Collatz problem* (Rahil Banthia).

## Contribution

Lau's chain propagates a 3-adic density backward along Syracuse trajectories and needs a seed: an odd number in a prescribed residue class modulo $3^q$ that reaches $1$. The conductor $q$ and the seed height set the tower exponent; in Lau's chain $q\approx 2^{162}$.

Here the chain runs at fixed binary time. Backward trajectories are binary words of a fixed length per generation, built from blocks whose number of odd steps stays in a window around half the block length. Each generation step is controlled by Lau's transfer and mixing estimates, and the terminal step by his census bound, both used through the upstream formalization. The propagation errors are summed by a budget certificate that the Lean kernel checks with exact integer arithmetic. With the schedule row B ($S_0=11\cdot 2^{119}$) the conductor is $q\approx 2^{121.58}$.

The seed is the multi-step backward seed of the [$1/2^{2^{2^{156}}}$ package](https://github.com/anotb/collatz-density-156), now at conductor $q$: the exponents of the path lie in disjoint windows, a Fourier covering argument on $\mathbb{Z}/3^n$ shows every residue class is reached, and 100 levels of elementary 3-adic van der Corput differencing bound the window sums of $e(a2^x/3^t)$. The seed is below $2^{2^{2^{116}-2}}$, which gives the density $1/2^{2^{2^{116}}}$. The seed construction is taken from §7 of [Cinna Davis's notes](https://github.com/1337isnot1337/collatz/blob/4cb67ce4ef9c614cda1f5d560f67f852877a957f/research/lau-density-constants.md); the fixed-binary-time chain is new here.

Assuming Korobov's Theorem 4, the van der Corput levels are replaced by Korobov's window bound at the same conductor: with window exponent $\ell=5\cdot2^{87}$, $2^{120}$ seed steps and $T=q+2^{120}$, the inequality $15\cdot10^6\,T^2\le\ell^3$ bounds each length-$L$ window sum used in the cover by $L/81$, for $3\nmid a$ and $2\le t\le T$, which is enough for every block of the covering argument. The seed is then below $2^{2^{2^{90}-2}}$, giving the density $1/2^{2^{2^{90}}}$.

## Read the proof

- [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean): the four statements, Lau's definitions, `KorobovThm4Base2` and the proof entry point.
- [Level/FixedTime/Final.lean](Level/FixedTime/Final.lean): the row B seed and `density_unconditional_116`. It also proves $1/2^{2^{2^{117}}}$ with the schedule row A, which the Challenge does not use.
- [Level/FixedTime/Korobov.lean](Level/FixedTime/Korobov.lean): the conditional route at $1/2^{2^{2^{90}}}$, with the single-window criterion `korobov_crit_window`, the row B Korobov seed and `density_of_korobov_90`.
- [Level/FixedTime/Schedule.lean](Level/FixedTime/Schedule.lean) and [Rows.lean](Level/FixedTime/Rows.lean): the abstract schedule, the conditions it must satisfy, and rows A and B.
- [Word.lean](Level/FixedTime/Word.lean), [Transfer.lean](Level/FixedTime/Transfer.lean), [Count.lean](Level/FixedTime/Count.lean) and [Propagation.lean](Level/FixedTime/Propagation.lean): binary words, the transfer operators, the class histogram and one generation step.
- [Terminal.lean](Level/FixedTime/Terminal.lean), [Census.lean](Level/FixedTime/Census.lean) and [Clock.lean](Level/FixedTime/Clock.lean): the terminal family, the census and the two clocks.
- [Budget.lean](Level/FixedTime/Budget.lean), [Tail.lean](Level/FixedTime/Tail.lean), [Cert.lean](Level/FixedTime/Cert.lean) and [RowBudget.lean](Level/FixedTime/RowBudget.lean): the budget certificate, evaluated with `decide +kernel`.
- [Main.lean](Level/FixedTime/Main.lean): the assembly from a seed to the density.
- [Seed.lean](Level/FixedTime/Seed.lean) and [Level/FormA/](Level/FormA): the seed at a general conductor, the covering theorem and the van der Corput levels. [Level/FormA/Korobov.lean](Level/FormA/Korobov.lean) holds `KorobovThm4Base2` and the Korobov window bounds used by the conditional theorems.
- [Level/Param.lean](Level/Param.lean) and [Level/clock_mninternal.lean](Level/clock_mninternal.lean): Lau's final count with a multi-step seed of parametric height. [Level/Final.lean](Level/Final.lean) and the conductor-$q_*$ assembly at the end of [Level/FormA/Korobov.lean](Level/FormA/Korobov.lean) are earlier conditional routes from the $1/2^{2^{2^{156}}}$ package; they are imported but the Challenge does not use them.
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
