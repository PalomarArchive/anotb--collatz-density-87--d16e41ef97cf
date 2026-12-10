/- Apache-2.0. `collatz`, `ReachWithin` and `collatzAccel` are copied verbatim from
`Challenge/Basic.lean` of AxiomMath/CollatzPositiveDensity at commit
c2e1f71e5ac8f54292d633cda70d23853c4e2c42 (Kenny Lau, Axiom Math). Statements adapted by
Rahil Banthia. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Explicit positive density for Collatz convergence at `1 / 2^2^2^116`

Kenny Lau proved, and AxiomMath/CollatzPositiveDensity formalised, that for every `N` at least
`⌊N / 2^2^2^163⌋` of the `n < N` reach `1` within `⌊10.46 log n⌋` Collatz steps, and that the
same count of odd `n < N` do so while also reaching `1` within `⌊3.4881 log n⌋` accelerated
Collatz (Syracuse) steps.

This file states both theorems with the constant `1 / 2^2^2^116`, and both again with
`1 / 2^2^2^90` under the hypothesis `KorobovThm4Base2`, an explicit exponential sum bound from
Korobov (1972). The step bounds, the counting convention and the three definitions are those of
the upstream challenge; the definitions are copied word for word.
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

namespace Collatz116

/-- **Ordinary clock.** For every `N`, at least `⌊N / 2^2^2^116⌋` of the `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 116 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  sorry

/-- **Both clocks.** For every `N`, at least `⌊N / 2^2^2^116⌋` of the odd `n < N` reach `1` in at
most `⌊10.46 log n⌋` Collatz steps and in at most `⌊3.4881 log n⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_one (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 116 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  sorry

/-- Korobov's Theorem 4 for base `2` and modulus a power of `3`.

N. M. Korobov, *On the distribution of digits in periodic fractions*, Mat. Sb. 89(131) (1972),
654–670, Theorem 4 (p. 666); English translation Math. USSR-Sb. 18 (1972), 659–676. For
`(q, p) = (a, p) = 1`, `α > 12β`, `P^r = p^α` and `3/2 < r < α/(8β)`, Theorem 4 bounds
`|∑_{x=0}^{P-1} exp(2πi a q^x / p^α)|` by `3 P^(1 - γ/r^2)` with `γ = 1/(3·10^6)`. For `q = 2`
and `p = 3` the order of `2` mod `3` is `2` and `β = 1`.

The statement below is that case. `ZMod.stdAddChar` sends `z mod 3^α` to `exp(2πi z / 3^α)`.
The exponent `r` is defined by `P^r = 3^α`, and `2 ≤ P` only restricts the range (`P = 1` would
give `r` undefined). -/
def KorobovThm4Base2 : Prop :=
  ∀ (α P : ℕ) (a : ℤ), ¬ (3 : ℤ) ∣ a → 12 < α → 2 ≤ P →
    let r : ℝ := α * Real.log 3 / Real.log P
    3 / 2 < r → r < (α : ℝ) / 8 →
    ‖∑ x ∈ Finset.range P, ZMod.stdAddChar (((a * 2 ^ x : ℤ)) : ZMod (3 ^ α))‖ <
      3 * (P : ℝ) ^ (1 - (1 / (3 * 10 ^ 6) : ℝ) / r ^ 2)

/-- **Ordinary clock, assuming Korobov's Theorem 4.** Under `KorobovThm4Base2`, for every `N` at
least `⌊N / 2^2^2^90⌋` of the `n < N` reach `1` in at most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one_of_korobov (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  sorry

/-- **Both clocks, assuming Korobov's Theorem 4.** Under `KorobovThm4Base2`, for every `N` at
least `⌊N / 2^2^2^90⌋` of the odd `n < N` reach `1` in at most `⌊10.46 log n⌋` Collatz steps and
in at most `⌊3.4881 log n⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_one_of_korobov
    (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  sorry

end Collatz116
