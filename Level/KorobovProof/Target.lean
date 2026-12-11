module

public import Level.FixedTime.Korobov
public import Level.KorobovProof.Sharp

/-!
# G3: the uniform window theorem and the unconditional densities

The assembly of the Korobov-free route (reconstruction §5–§7, paper Section 9).

* `windowBound_uniform`: under `b ≥ 2^69`, `3b + 12 ≤ ℓ`, `N = (T - 2)/b < 2^38` and `C N² ≤ b`,
  every conductor `3 ≤ t ≤ T - 1` has `WindowBound t (2·3^ℓ) (1/81)`. The constant `C` is
  `windowC = 1176`, as in reconstruction §5. Degrees `n < 1000` use the crude G1 (`b ≥ 2^69`
  gives `2000 n² ≤ b`), larger degrees the sharp G1 (`Sharp.lean`).
* `density_90`, `density_87`, `density_87_collatz`: the challenge counts at density
  `1 / 2^2^2^K` with **no** hypothesis, through `formAq_of_windowBound`
  (`Level/FixedTime/Seed.lean`) exactly as `density_of_korobov_90` uses it.

The heights are compared through `height_90_of` (`3^80 < 2^127`, referee item G1).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.KorobovProof

open DesignP FixedTime

/-- The constant in the hypothesis `windowC · N² ≤ b` of the uniform window theorem. -/
def windowC : ℕ := 1176

/-- **G3, uniform window theorem.** -/
theorem windowBound_uniform {ℓ b T : ℕ} (hb : 2 ^ 69 ≤ b) (hℓ : 3 * b + 12 ≤ ℓ) (hT : 3 ≤ T)
    (hN : (T - 2) / b < 2 ^ 38) (hbN : windowC * ((T - 2) / b) ^ 2 ≤ b) :
    ∀ t, 3 ≤ t → t ≤ T - 1 → WindowBound t (2 * 3 ^ ℓ) (1 / 81) := by
  intro t ht3 htT
  have hbig : 2 ^ 46 ≤ ℓ := by
    have := (Nat.pow_le_pow_right (n := 2) (by norm_num) (by norm_num : 46 ≤ 69)).trans hb
    omega
  by_cases hlow : t ≤ 40 * ℓ
  · -- low conductors: the seed schedule (`gen_windowBound`, `a = 45`, `i = 41`)
    have h := gen_windowBound (a := 45) (i := 41) (T := 40 * ℓ) (ℓ := ℓ) (by norm_num)
      (by norm_num) (by omega) (by omega) (by omega) hlow
    intro a ha x₀
    exact (h a ha x₀).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · -- high conductors: G1, G2 and the shift average (`window_high`)
    push Not at hlow
    have hb0 : 0 < b := by omega
    have hN' : (t - 1) / b ≤ (T - 2) / b := Nat.div_le_div_right (by omega)
    have hn120 : 120 ≤ (t - 1) / b := (Nat.le_div_iff_mul_le hb0).2 (by omega)
    have hn' : (t - 1) / b < 3 ^ 24 := lt_of_le_of_lt hN' (lt_of_lt_of_le hN (by norm_num))
    have hsq : (t - 1) / b * ((t - 1) / b) ≤ (T - 2) / b * ((T - 2) / b) :=
      Nat.mul_le_mul hN' hN'
    have h24 : 24 * ((t - 1) / b) ≤ (t - 1) / b * ((t - 1) / b) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [windowC, sq] at hbN
    refine window_high (by omega) hℓ (by omega) (by omega) hn' (by omega) ?_
    intro a' Q hQ hcop hQb
    by_cases hsmall : (t - 1) / b < 1000
    · -- moderate degree: `b ≥ 2^69` already gives the crude condition
      have : (t - 1) / b * ((t - 1) / b) < 1000 * 1000 := Nat.mul_lt_mul'' hsmall hsmall
      exact dsum_le hn120 hn' (by omega) a' Q hQ hcop hQb
    · -- large degree: the sharp G1 under `1176 N² ≤ b`
      exact dsum_le_sharp (by omega) hn' (by omega) a' Q hQ hcop hQb

/-- **Form A at conductor `q` from the uniform window theorem**, general parameters. -/
theorem formAq_of_window {q ℓ b s H R : ℕ} (hb : 2 ^ 69 ≤ b) (hℓ : 3 * b + 12 ≤ ℓ) (hs3 : 3 ≤ s)
    (hℓQ : ℓ ≤ q + s - 1) (hN : (q + s - 2) / b < 2 ^ 38)
    (hbN : windowC * ((q + s - 2) / b) ^ 2 ≤ b) (hs : q + 2 ≤ 3 * (s - 2))
    (hH : (s + 1) * (2 * 3 ^ ℓ) ≤ H) (hR : s ≤ R) (hlow : 16544 < s) : FormAq q H R := by
  have hδ : (1 / 81 : ℝ) = 1 / 3 ^ (5 - 1) := by norm_num
  refine formAq_of_windowBound (L := 2 * 3 ^ ℓ) (δ := 1 / 81) hs3 ?_ ?_ (by norm_num) ?_ ?_ hH hR ?_
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact ⟨3 ^ m, by ring⟩
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hℓQ)
  · intro t ht1 ht2
    exact windowBound_uniform (T := q + s) hb hℓ (by omega) hN hbN t ht1 ht2
  · rw [hδ]
    exact gen_crit (by norm_num) hs
  · have h3 : 3 ≤ 3 ^ ℓ := Nat.le_self_pow (by omega) 3
    have := Nat.mul_le_mul_left s h3
    nlinarith

set_option exponentiation.threshold 512 in
/-- **Form A, row B, from the uniform window theorem.** -/
theorem formAq_rowB_of_window {ℓ b H : ℕ} (hb : 2 ^ 69 ≤ b) (hℓ : 3 * b + 12 ≤ ℓ)
    (hℓQ : ℓ ≤ rowB.q + 2 ^ 120 - 1) (hN : (rowB.q + 2 ^ 120 - 2) / b < 2 ^ 38)
    (hbN : windowC * ((rowB.q + 2 ^ 120 - 2) / b) ^ 2 ≤ b)
    (hH : (2 ^ 120 + 1) * (2 * 3 ^ ℓ) ≤ H) : FormAq rowB.q H (2 ^ 320) :=
  formAq_of_window hb hℓ (by norm_num) hℓQ hN hbN (by rw [rowB_q]; norm_num) hH
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)

set_option exponentiation.threshold 512 in
/-- **Density `1 / 2^2^2^90`, unconditional.** Row B with `ℓ = 5·2^87`, `b = ℓ/4`. -/
theorem density_90 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have hA : FormAq rowB.q (2 ^ (2 ^ 90 - 2)) (2 ^ 320) := by
    refine formAq_rowB_of_window (ℓ := 5 * 2 ^ 87) (b := 5 * 2 ^ 85) (by norm_num) (by norm_num)
      ?_ ?_ ?_ height_90
    all_goals (rw [rowB_q]; norm_num [windowC])
  exact Sched.density_of_formAq (e := 2 ^ 90) (c := 2 ^ 352) rowB_good hA
    (by exact_mod_cast mkRow_aR_one_le rowB_range) (by exact_mod_cast stepBound_le_clock)
    exponent_bounds_90.1 exponent_bounds_90.2 N

/-- `(2^120 + 1) · 2 · 3^(5·2^84) ≤ 2^(2^87 - 2)`: `height_90_of` at `y = 2^80`. -/
theorem height_87 : (2 ^ 120 + 1) * (2 * 3 ^ (5 * 2 ^ 84)) ≤ 2 ^ (2 ^ 87 - 2) := by
  have h84 : (5 : ℕ) * 2 ^ 84 = 80 * 2 ^ 80 := by norm_num
  have h87 : (2 : ℕ) ^ 87 = 128 * 2 ^ 80 := by norm_num
  have h := height_90_of (y := 2 ^ 80) (by norm_num)
  rw [← h84, ← h87] at h
  exact h

set_option exponentiation.threshold 512 in
/-- **Density `1 / 2^2^2^87`, unconditional.** Row B with `ℓ = 5·2^84`, `b = ⌊(ℓ - 12)/3⌋`. -/
theorem density_87 (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 87 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have hA : FormAq rowB.q (2 ^ (2 ^ 87 - 2)) (2 ^ 320) := by
    refine formAq_rowB_of_window (ℓ := 5 * 2 ^ 84) (b := (5 * 2 ^ 84 - 12) / 3) (by norm_num)
      (by norm_num) ?_ ?_ ?_ height_87
    all_goals (rw [rowB_q]; norm_num [windowC])
  have he := exponent_bounds_of_le (a := 2 ^ 87 - 2) (by norm_num)
  rw [show 2 ^ 87 - 2 + 2 = 2 ^ 87 by norm_num] at he
  exact Sched.density_of_formAq (e := 2 ^ 87) (c := 2 ^ 352) rowB_good hA
    (by exact_mod_cast mkRow_aR_one_le rowB_range) (by exact_mod_cast stepBound_le_clock)
    he.1 he.2 N

/-- **Ordinary clock alone**, density `1 / 2^2^2^87`, unconditional. -/
theorem density_87_collatz (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 87 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} := by
  refine (density_87 N).trans (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1⟩

end CollatzPosDens.Level.KorobovProof
