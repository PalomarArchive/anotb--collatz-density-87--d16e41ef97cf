/- Apache-2.0. `collatz`, `ReachWithin` and `collatzAccel` are copied verbatim from
`Challenge/Basic.lean` of AxiomMath/CollatzPositiveDensity at commit
c2e1f71e5ac8f54292d633cda70d23853c4e2c42 (Kenny Lau, Axiom Math). Statements adapted by
Rahil Banthia. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit positive density for Collatz convergence at `1 / 2^2^2^87`

Kenny Lau proved, and AxiomMath/CollatzPositiveDensity formalised, that for every `N` at least
`⌊N / 2^2^2^163⌋` of the `n < N` reach `1` within `⌊10.46 log n⌋` Collatz steps, and that the
same count of odd `n < N` do so while also reaching `1` within `⌊3.4881 log n⌋` accelerated
Collatz (Syracuse) steps.

This file states both theorems with the constant `1 / 2^2^2^87`, with no hypotheses. The step
bounds, the counting convention and the three definitions are those of the upstream challenge;
the definitions are copied word for word.
-/

@[expose] public section

open Finset

/-- The Collatz map: `n ↦ n / 2` for even `n`, and `n ↦ 3n + 1` for odd `n`. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The orbit of `f` starting from `n` reaches target within `steps` steps. -/
@[reducible]
def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

/-- Accelerated Collatz map, aka Syracuse map. Sends odd `n` to `3n + 1` divided by the highest
power of 2 that divides `3n + 1`. -/
def collatzAccel (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

namespace Collatz87

/-- **Ordinary clock.** For every `N`, at least `⌊N / 2^2^2^87⌋` of the `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 87 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  sorry

/-- **Both clocks.** For every `N`, at least `⌊N / 2^2^2^87⌋` of the odd `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps and in at most `⌊3.4881 log n⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 87 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  sorry

end Collatz87
