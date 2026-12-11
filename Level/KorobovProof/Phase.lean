module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The phase `ex x = exp (2πi x)` and finite orthogonality

Blueprint milestone B, first layer.

* `ex x = exp (2πi x)` on `ℝ`, with `ex_add`, `ex_sum`, `ex_neg` (conjugate), `norm_ex`,
  `ex_add_int` (period `1`).
* `sum_range_ex`: `∑_{s < Q} ex (s b / Q) = Q [Q ∣ b]` for every `Q ≥ 1` and `b : ℤ`.
* `plancherel`: for `a` coprime to `Q`, the unnormalized transform `F ↦ (∑_r ex (a s r / Q) F r)_s`
  on `ℤ/Q` has `∑_s ‖·‖² = Q ∑_r ‖F r‖²`, i.e. operator norm `√Q`.

The modulus `Q` is a variable throughout.
-/

@[expose] public section

open Finset Complex ComplexConjugate

namespace CollatzPosDens.Level.KorobovProof

/-- The additive character `x ↦ exp (2πi x)` of `ℝ`, with values in `ℂ`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * I)

theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := norm_exp_ofReal_mul_I _

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, ex, ex, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ex_add, ih]

theorem ex_neg (x : ℝ) : ex (-x) = conj (ex x) := by
  rw [ex, ex, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem ex_int (m : ℤ) : ex m = 1 := by
  rw [ex, ← Complex.exp_int_mul_two_pi_mul_I m]
  congr 1
  push_cast
  ring

theorem ex_add_int (x : ℝ) (m : ℤ) : ex (x + m) = ex x := by
  rw [ex_add, ex_int, mul_one]

theorem ex_intCast_div (Q : ℕ) [NeZero Q] (j : ℤ) :
    ex (j / Q) = ZMod.stdAddChar (j : ZMod Q) := by
  rw [ZMod.stdAddChar_coe, ex]
  congr 1
  push_cast
  ring

/-- **Finite orthogonality.** `∑_{s < Q} ex (s b / Q) = Q [Q ∣ b]`. -/
theorem sum_range_ex {Q : ℕ} (hQ : 0 < Q) (b : ℤ) :
    ∑ s ∈ range Q, ex (s * b / Q) = if (Q : ℤ) ∣ b then (Q : ℂ) else 0 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h := AddChar.sum_mulShift ((b : ZMod Q)) (ZMod.isPrimitive_stdAddChar Q)
  have h2 : ∑ s ∈ range Q, ex (s * b / Q) =
      ∑ x : ZMod Q, ZMod.stdAddChar (x * (b : ZMod Q)) := by
    refine Finset.sum_nbij' (fun s => (s : ZMod Q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro s _
      exact mem_coe.2 (mem_univ _)
    · intro x _
      exact mem_coe.2 (mem_range.2 (ZMod.val_lt x))
    · intro s hs
      exact ZMod.val_cast_of_lt (mem_range.1 hs)
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro s _
      have := ex_intCast_div Q ((s : ℤ) * b)
      push_cast at this
      rw [this]
  rw [h2, h, ZMod.card]
  by_cases hb : (Q : ℤ) ∣ b
  · have h0 : (b : ZMod Q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b Q).2 hb
    simp [h0, hb]
  · have h0 : (b : ZMod Q) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b Q).1 h0)
    simp [h0, hb]

/-- For `r, r' < Q` and `a` coprime to `Q`: `Q ∣ a (r - r')` iff `r = r'`. -/
theorem dvd_mul_sub_iff {Q : ℕ} {a : ℤ} (ha : IsCoprime a (Q : ℤ)) {r r' : ℕ} (hr : r < Q)
    (hr' : r' < Q) : (Q : ℤ) ∣ a * ((r : ℤ) - r') ↔ r = r' := by
  constructor
  · intro h
    have h1 : (Q : ℤ) ∣ (r : ℤ) - r' := ha.symm.dvd_of_dvd_mul_left h
    have h2 : |(r : ℤ) - r'| < Q := by
      rw [abs_sub_lt_iff]
      omega
    have := Int.eq_zero_of_abs_lt_dvd h1 h2
    omega
  · rintro rfl
    simp

/-- **Plancherel on `ℤ/Q` with unit numerator.** -/
theorem plancherel {Q : ℕ} (hQ : 0 < Q) {a : ℤ} (ha : IsCoprime a (Q : ℤ)) (F : ℕ → ℂ) :
    ∑ s ∈ range Q, ‖∑ r ∈ range Q, ex (a * s * r / Q) * F r‖ ^ 2 =
      Q * ∑ r ∈ range Q, ‖F r‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have key : ∀ s r r' : ℕ, ex (a * s * r / Q) * F r * conj (ex (a * s * r' / Q) * F r') =
      F r * conj (F r') * ex (s * (a * ((r : ℤ) - r') : ℤ) / Q) := by
    intro s r r'
    rw [map_mul, ← ex_neg,
      show (s : ℝ) * ((a * ((r : ℤ) - r') : ℤ) : ℝ) / Q = a * s * r / Q + -(a * s * r' / Q) by
        push_cast; ring, ex_add]
    ring
  calc ∑ s ∈ range Q, (∑ r ∈ range Q, ex (a * s * r / Q) * F r) *
        conj (∑ r ∈ range Q, ex (a * s * r / Q) * F r)
      = ∑ r ∈ range Q, ∑ r' ∈ range Q, F r * conj (F r') *
          ∑ s ∈ range Q, ex (s * (a * ((r : ℤ) - r') : ℤ) / Q) := by
        simp_rw [map_sum, sum_mul_sum, key, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
    _ = ∑ r ∈ range Q, ∑ r' ∈ range Q, F r * conj (F r') * (if r = r' then (Q : ℂ) else 0) := by
        refine sum_congr rfl fun r hr => sum_congr rfl fun r' hr' => ?_
        rw [sum_range_ex hQ, if_congr (dvd_mul_sub_iff ha (mem_range.1 hr) (mem_range.1 hr'))
          rfl rfl]
    _ = (Q : ℂ) * ∑ r ∈ range Q, F r * conj (F r) := by
        simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, mul_sum]
        refine sum_congr rfl fun r hr => ?_
        simp only [mem_range.1 hr, ↓reduceIte]
        ring

end CollatzPosDens.Level.KorobovProof
