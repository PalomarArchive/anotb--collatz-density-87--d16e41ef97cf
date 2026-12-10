/- Apache-2.0. Rahil Banthia. The definitions `collatz`, `ReachWithin` and `collatzAccel` come
from the unchanged upstream `CollatzPosDens.Definitions`. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Level.FixedTime.Final
public import Level.FixedTime.Korobov

/-!
# Proofs of the Challenge statements

`collatz`, `ReachWithin` and `collatzAccel` are the upstream constants from
`CollatzPosDens/Definitions.lean`, which repeats the upstream challenge word for word. The proofs
are `density_unconditional_116_collatz` and `density_unconditional_116`
(`Level/FixedTime/Final.lean`), and `density_of_korobov_90_collatz` and `density_of_korobov_90`
(`Level/FixedTime/Korobov.lean`). `KorobovThm4Base2` below is the Challenge definition; it unfolds
to `CollatzPosDens.Level.DesignP.KorobovThm4Base2`.
-/

@[expose] public section

open Finset

namespace Collatz116

/-- **Ordinary clock.** For every `N`, at least `⌊N / 2^2^2^116⌋` of the `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 116 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.FixedTime.density_unconditional_116_collatz N

/-- **Both clocks.** For every `N`, at least `⌊N / 2^2^2^116⌋` of the odd `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps and in at most `⌊3.4881 log n⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 116 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.FixedTime.density_unconditional_116 N

/-- Korobov's Theorem 4 for base `2` and modulus a power of `3` (see the Challenge). -/
def KorobovThm4Base2 : Prop :=
  ∀ (α P : ℕ) (a : ℤ), ¬ (3 : ℤ) ∣ a → 12 < α → 2 ≤ P →
    let r : ℝ := α * Real.log 3 / Real.log P
    3 / 2 < r → r < (α : ℝ) / 8 →
    ‖∑ x ∈ Finset.range P, ZMod.stdAddChar (((a * 2 ^ x : ℤ)) : ZMod (3 ^ α))‖ <
      3 * (P : ℝ) ^ (1 - (1 / (3 * 10 ^ 6) : ℝ) / r ^ 2)

/-- **Ordinary clock, assuming Korobov's Theorem 4.** -/
theorem positive_density_collatz_reaches_one_of_korobov (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.FixedTime.density_of_korobov_90_collatz hK N

/-- **Both clocks, assuming Korobov's Theorem 4.** -/
theorem positive_density_collatz_and_collatzAccel_reaches_one_of_korobov
    (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  CollatzPosDens.Level.FixedTime.density_of_korobov_90 hK N

end Collatz116
