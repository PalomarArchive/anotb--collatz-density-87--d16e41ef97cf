/- Apache-2.0. Rahil Banthia. The definitions `collatz`, `ReachWithin` and `collatzAccel` come
from the unchanged upstream `CollatzPosDens.Definitions`. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Level.KorobovProof.Target

/-!
# Proofs of the Challenge statements

`collatz`, `ReachWithin` and `collatzAccel` are the upstream constants from
`CollatzPosDens/Definitions.lean`, which repeats the upstream challenge word for word. The proofs
are `density_87_collatz` and `density_87` (`Level/KorobovProof/Target.lean`).
-/

@[expose] public section

open Finset

namespace Collatz87

/-- **Ordinary clock.** For every `N`, at least `⌊N / 2^2^2^87⌋` of the `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 87 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.KorobovProof.density_87_collatz N

/-- **Both clocks.** For every `N`, at least `⌊N / 2^2^2^87⌋` of the odd `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps and in at most `⌊3.4881 log n⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 87 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.KorobovProof.density_87 N

end Collatz87
