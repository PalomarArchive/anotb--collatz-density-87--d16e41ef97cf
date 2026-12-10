module

public import Level.FixedTime.RowBudget

/-!
# Fixed binary time: density `1 / 2^2^2^116` (and the `117` fallback)

* `formAq_rowB : FormAq rowB.q (2^(2^116 - 2)) (2^320)` (elementary seed, `a = 115`, `i = 100`).
* `density_unconditional_116`: the challenge's joint `t = 1` count at density `1 / 2^2^2^116`.
* `density_unconditional_116_collatz`: the ordinary clock alone.
* `formAq_rowA`, `density_unconditional_117`, `density_unconditional_117_collatz`: row A
  (`a = 116`, `i = 100`), the fallback that needs only the `2^96` envelope in the budget.

Clock constant `c = 2^352 = covExp` and step bound `R = 2^320`, so the exponent inequalities are
`exponent_bounds_of_le` verbatim; the large powers are never evaluated.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 512 in
/-- `3 · 2^320 + 2 ≤ 2^352 / 128`. -/
theorem stepBound_le_clock : (3 * (2 ^ 320 : ℕ) + 2 : ℝ) ≤ ((2 ^ 352 : ℕ) : ℝ) / 128 := by
  norm_num

/-- The two exponent inequalities at `H = 2^(2^116 - 2)`, `e = 2^116`. -/
theorem exponent_bounds_116 :
    5 + 2 ^ 352 + 2 ^ (2 ^ 116 - 2) ≤ 2 ^ 2 ^ 116 ∧ 212 + 3 * 2 ^ (2 ^ 116 - 2) ≤ 2 ^ 2 ^ 116 := by
  have h := exponent_bounds_of_le (a := 2 ^ 116 - 2) (by norm_num)
  rwa [show 2 ^ 116 - 2 + 2 = 2 ^ 116 by norm_num] at h

/-- The two exponent inequalities at `H = 2^(2^117 - 2)`, `e = 2^117`. -/
theorem exponent_bounds_117 :
    5 + 2 ^ 352 + 2 ^ (2 ^ 117 - 2) ≤ 2 ^ 2 ^ 117 ∧ 212 + 3 * 2 ^ (2 ^ 117 - 2) ≤ 2 ^ 2 ^ 117 := by
  have h := exponent_bounds_of_le (a := 2 ^ 117 - 2) (by norm_num)
  rwa [show 2 ^ 117 - 2 + 2 = 2 ^ 117 by norm_num] at h

set_option exponentiation.threshold 512 in
/-- **Seed, row B**: Form A at conductor `rowB.q ≈ 2^121.58`, height `2^(2^116 - 2)`. -/
theorem formAq_rowB : FormAq rowB.q (2 ^ (2 ^ 116 - 2)) (2 ^ 320) := by
  refine formAq_elementary_of (a := 115) (i := 100) (ℓ := 2 ^ 115) (s := 2 ^ 115) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ height_115
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  · rw [rowB_q]; norm_num
  · rw [rowB_q]; norm_num
  · rw [rowB_q]; norm_num

set_option exponentiation.threshold 512 in
/-- **Seed, row A**: Form A at conductor `rowA.q ≈ 2^122.12`, height `2^(2^117 - 2)`. -/
theorem formAq_rowA : FormAq rowA.q (2 ^ (2 ^ 117 - 2)) (2 ^ 320) := by
  refine formAq_elementary_of (a := 116) (i := 100) (ℓ := 2 ^ 116) (s := 2 ^ 116) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ height_116
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  · rw [rowA_q]; norm_num
  · rw [rowA_q]; norm_num
  · rw [rowA_q]; norm_num

set_option exponentiation.threshold 512 in
/-- **Density `1 / 2^2^2^116`.** For every `N`, `⌊N / 2^2^2^116⌋` is at most the number of odd
`n < N` that reach `1` within `⌊10.46 log n⌋` Collatz steps and `⌊3.4881 log n⌋` Syracuse
steps. -/
theorem density_unconditional_116 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 116 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  Sched.density_of_formAq (e := 2 ^ 116) (c := 2 ^ 352) rowB_good formAq_rowB
    (by exact_mod_cast mkRow_aR_one_le rowB_range) (by exact_mod_cast stepBound_le_clock)
    exponent_bounds_116.1 exponent_bounds_116.2 N

/-- **Ordinary clock alone**, density `1 / 2^2^2^116`. -/
theorem density_unconditional_116_collatz (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 116 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} := by
  refine (density_unconditional_116 N).trans (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1⟩

set_option exponentiation.threshold 512 in
/-- **Fallback, density `1 / 2^2^2^117`** (row A). -/
theorem density_unconditional_117 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 117 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  Sched.density_of_formAq (e := 2 ^ 117) (c := 2 ^ 352) rowA_good formAq_rowA
    (by exact_mod_cast mkRow_aR_one_le rowA_range) (by exact_mod_cast stepBound_le_clock)
    exponent_bounds_117.1 exponent_bounds_117.2 N

/-- **Fallback, ordinary clock alone**, density `1 / 2^2^2^117`. -/
theorem density_unconditional_117_collatz (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 117 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} := by
  refine (density_unconditional_117 N).trans (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1⟩

end CollatzPosDens.Level.FixedTime
