module

public import Level.KorobovProof.Gain

/-!
# G1 sharp: the middle axes

Reconstruction §5, stronger version at `k = 4n²`. Every axis `d = j + 1` keeps both terms of
`√Q + kX^d/√Q` under (5), so `B_d ≤ (k+1) X^(min(d, max((n-d+2)/2, (3d-n)/2)))` (`axis_le2`).
The saving `d - min(…)` is the tent `g(d) = min((3d-n)/2, (n-d)/2)` up to `1`; summing the two
slopes gives `∏ B_d ≤ (k+1)^n X^(D - (n²/12 - 2n))` (`prod_axis_sharp`).

* `final_numeric_sharp`: for `1000 ≤ n` and `1176 n² ≤ b` the constants fit into
  `X^(n²/12 - 2n - D/20)`, through `82^80 ≤ 3^321`.
* `dsum_le_sharp`: `|S| ≤ X²/82` for `1000 ≤ n < 3^24`, `1176 n² ≤ b` and (5).
-/

@[expose] public section

open Finset Real
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

/-- The sharp exponent of axis `j` (degree `d = j + 1`): `min(d, max((n-d+2)/2, (3d-n)/2))`. -/
noncomputable def ax2 (n j : ℕ) : ℝ :=
  min ((j : ℝ) + 1) (max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2))

theorem axis_le2 {n k j : ℕ} (hj : j < n) {X : ℝ} (hX : 1 ≤ X) {Q : ℕ}
    (hQlo : X ^ (n - (j + 1)) ≤ Q) (hQhi : (Q : ℝ) ≤ X ^ (n - (j + 1) + 2)) :
    min ((k : ℝ) * X ^ (j + 1)) (√(Q : ℝ) + (k : ℝ) * X ^ (j + 1) / √(Q : ℝ)) ≤
      ((k : ℝ) + 1) * X ^ ax2 n j := by
  have hX0 : 0 < X := by linarith
  by_cases hc : (j : ℝ) + 1 ≤ max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2)
  · have hax : ax2 n j = (j : ℝ) + 1 := min_eq_left hc
    rw [hax]
    calc _ ≤ (k : ℝ) * X ^ (j + 1) := min_le_left _ _
      _ ≤ ((k : ℝ) + 1) * X ^ (j + 1) := by gcongr; linarith
      _ = _ := by
          rw [← rpow_natCast]
          push_cast
          ring_nf
  · have hax : ax2 n j =
        max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2) :=
      min_eq_right (le_of_lt (not_le.1 hc))
    rw [hax]
    have hcast : ((n - (j + 1) : ℕ) : ℝ) = n - (j + 1) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hcast2 : ((n - (j + 1) + 2 : ℕ) : ℝ) = n - (j + 1) + 2 := by
      rw [Nat.cast_add, hcast]
      norm_num
    have hsq_hi : √(Q : ℝ) ≤ X ^ (((n : ℝ) - (j + 1) + 2) / 2) := by
      rw [Real.sqrt_eq_rpow, show ((n : ℝ) - (j + 1) + 2) / 2 =
        ((n - (j + 1) + 2 : ℕ) : ℝ) * (1 / 2) by rw [hcast2]; ring, rpow_mul hX0.le, rpow_natCast]
      exact rpow_le_rpow (Nat.cast_nonneg _) hQhi (by norm_num)
    have hsq_lo : X ^ (((n : ℝ) - (j + 1)) / 2) ≤ √(Q : ℝ) := by
      rw [Real.sqrt_eq_rpow, show ((n : ℝ) - (j + 1)) / 2 =
        ((n - (j + 1) : ℕ) : ℝ) * (1 / 2) by rw [hcast]; ring, rpow_mul hX0.le, rpow_natCast]
      exact rpow_le_rpow (by positivity) hQlo (by norm_num)
    have hpos : 0 < X ^ (((n : ℝ) - (j + 1)) / 2) := rpow_pos_of_pos hX0 _
    have t1 : √(Q : ℝ) ≤
        X ^ max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2) :=
      hsq_hi.trans (rpow_le_rpow_of_exponent_le hX (le_max_left _ _))
    have t2 : (k : ℝ) * X ^ (j + 1) / √(Q : ℝ) ≤
        k * X ^ max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2) := by
      rw [div_le_iff₀ (hpos.trans_le hsq_lo)]
      calc (k : ℝ) * X ^ (j + 1) =
            k * (X ^ ((3 * ((j : ℝ) + 1) - n) / 2) * X ^ (((n : ℝ) - (j + 1)) / 2)) := by
            rw [← rpow_add hX0, ← rpow_natCast]
            congr 2
            push_cast
            ring
        _ ≤ k * (X ^ max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2) *
            √(Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (rpow_le_rpow_of_exponent_le hX (le_max_right _ _)) hsq_lo hpos.le
            (rpow_pos_of_pos hX0 _).le) (Nat.cast_nonneg _)
        _ = _ := by ring
    calc _ ≤ √(Q : ℝ) + (k : ℝ) * X ^ (j + 1) / √(Q : ℝ) := min_le_right _ _
      _ ≤ _ := add_le_add t1 t2
      _ = _ := by ring

theorem sav_nonneg (n j : ℕ) : 0 ≤ (j : ℝ) + 1 - ax2 n j := by
  have := min_le_left ((j : ℝ) + 1)
    (max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2))
  unfold ax2
  linarith

/-- Rising slope of the tent. -/
theorem sav_lower {n j : ℕ} (h : 4 * (j + 1) ≤ 2 * n + 2) :
    (3 * ((j : ℝ) + 1) - n - 2) / 2 ≤ (j : ℝ) + 1 - ax2 n j := by
  have hR : 4 * ((j : ℝ) + 1) ≤ 2 * n + 2 := by exact_mod_cast h
  have hmax : max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2) =
      ((n : ℝ) - (j + 1) + 2) / 2 := max_eq_left (by linarith)
  have := min_le_right ((j : ℝ) + 1)
    (max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2))
  unfold ax2
  rw [hmax] at this ⊢
  linarith

/-- Falling slope of the tent. -/
theorem sav_upper {n j : ℕ} (h : 2 * n + 2 ≤ 4 * (j + 1)) :
    ((n : ℝ) - (j + 1)) / 2 ≤ (j : ℝ) + 1 - ax2 n j := by
  have hR : 2 * (n : ℝ) + 2 ≤ 4 * ((j : ℝ) + 1) := by exact_mod_cast h
  have hmax : max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2) =
      (3 * ((j : ℝ) + 1) - n) / 2 := max_eq_right (by linarith)
  have := min_le_right ((j : ℝ) + 1)
    (max (((n : ℝ) - (j + 1) + 2) / 2) ((3 * ((j : ℝ) + 1) - n) / 2))
  unfold ax2
  rw [hmax] at this ⊢
  linarith

theorem sum_range_cast_id (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 : ((∑ i ∈ range m, i : ℕ) : ℝ) * 2 = m * ((m : ℝ) - 1) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, sum_range_id_mul_two, Nat.cast_mul,
      Nat.cast_sub hm]
    simp
  push_cast at h2
  linarith

theorem sum_ax2_le {n : ℕ} (hn : 12 ≤ n) :
    ∑ j : Fin n, ax2 n j ≤ Dn n - ((n : ℝ) ^ 2 / 12 - 2 * n) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ax2 n j) n]
  set s : ℕ → ℝ := fun j => (j : ℝ) + 1 - ax2 n j with hs
  have hs0 : ∀ j, 0 ≤ s j := fun j => sav_nonneg n j
  have hsplit : ∑ j ∈ range n, ax2 n j =
      ∑ j ∈ range n, ((j : ℝ) + 1) - ∑ j ∈ range n, s j := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hs]
    ring
  have hD : ∑ j ∈ range n, ((j : ℝ) + 1) = Dn n := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      sum_range_cast_id n (by omega)]
    unfold Dn
    ring
  set q := (n - 1) / 2 with hq
  set j1 := n - 1 - q with hj1
  set j0 := n / 3 with hj0
  set m := j1 - j0 with hm
  have hm1 : 1 ≤ m := by omega
  -- the two slopes
  have hsum : ∑ j ∈ range n, s j = ∑ j ∈ range j1, s j + ∑ j ∈ Ico j1 n, s j :=
    (sum_range_add_sum_Ico s (by omega)).symm
  have hlow : (3 * ((m : ℝ) * ((m : ℝ) - 1) / 2) - m) / 2 ≤ ∑ j ∈ range j1, s j := by
    have hsub : ∑ j ∈ Ico j0 j1, s j ≤ ∑ j ∈ range j1, s j :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (mem_Ico.1 hx).2)
        fun j _ _ => hs0 j
    refine le_trans ?_ hsub
    rw [sum_Ico_eq_sum_range, ← hm]
    have hterm : ∀ i ∈ range m, (3 * (i : ℝ) - 1) / 2 ≤ s (j0 + i) := by
      intro i hi
      have hi' := mem_range.1 hi
      have h3 : n ≤ 3 * j0 + 2 := by omega
      have h3R : (n : ℝ) ≤ 3 * j0 + 2 := by exact_mod_cast h3
      have := sav_lower (n := n) (j := j0 + i) (by omega)
      simp only [hs]
      push_cast at this ⊢
      linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
    rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one,
      sum_range_cast_id m hm1]
  have hup : ((q : ℝ) + 1) * q / 4 ≤ ∑ j ∈ Ico j1 n, s j := by
    rw [sum_Ico_eq_sum_range, show n - j1 = q + 1 by omega,
      ← sum_range_reflect (fun i => s (j1 + i)) (q + 1)]
    have hterm : ∀ i ∈ range (q + 1), (i : ℝ) / 2 ≤ s (j1 + (q + 1 - 1 - i)) := by
      intro i hi
      have hi' := mem_range.1 hi
      have he : j1 + (q + 1 - 1 - i) = n - 1 - i := by omega
      rw [he]
      have := sav_upper (n := n) (j := n - 1 - i) (by omega)
      have hc : ((n - 1 - i : ℕ) : ℝ) = n - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      simp only [hs]
      rw [hc] at this ⊢
      linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
    rw [← sum_div, sum_range_cast_id (q + 1) (by omega)]
    push_cast
    ring
  -- numerics
  have hmR : (n : ℝ) ≤ 6 * m + 3 := by
    have : n ≤ 6 * m + 3 := by omega
    exact_mod_cast this
  have hqR : (n : ℝ) ≤ 2 * q + 2 := by
    have : n ≤ 2 * q + 2 := by omega
    exact_mod_cast this
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : 0 ≤ ((m : ℝ) - (n - 3) / 6) * (3 * ((m : ℝ) + (n - 3) / 6) - 5) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ((q : ℝ) - (n - 2) / 2) * ((q : ℝ) + (n - 2) / 2 + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have htot : (n : ℝ) ^ 2 / 12 - 2 * n ≤ ∑ j ∈ range n, s j := by
    rw [hsum]
    nlinarith
  rw [hsplit, hD]
  linarith

theorem prod_axis_sharp {n k : ℕ} (hn : 12 ≤ n) {X : ℝ} (hX : 1 ≤ X) (Q : Fin n → ℕ)
    (hQ : ∀ i : Fin n, X ^ (n - (i.1 + 1)) ≤ Q i ∧ (Q i : ℝ) ≤ X ^ (n - (i.1 + 1) + 2)) :
    ∏ j : Fin n, min ((k : ℝ) * X ^ (j.1 + 1))
        (√(Q j : ℝ) + (k : ℝ) * X ^ (j.1 + 1) / √(Q j : ℝ)) ≤
      ((k : ℝ) + 1) ^ n * X ^ (Dn n - ((n : ℝ) ^ 2 / 12 - 2 * n)) := by
  have hX0 : 0 < X := by linarith
  calc _ ≤ ∏ j : Fin n, (((k : ℝ) + 1) * X ^ ax2 n j) :=
        prod_le_prod₀ (fun j _ => le_min (by positivity) (by positivity))
          fun j _ => axis_le2 j.2 hX (hQ j).1 (hQ j).2
    _ = ((k : ℝ) + 1) ^ n * X ^ (∑ j : Fin n, ax2 n j) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, rpow_sum_of_pos hX0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX (sum_ax2_le hn))
        (by positivity)

theorem final_numeric_sharp {n b : ℕ} (hn : 1000 ≤ n) (hb : 1176 * (n * n) ≤ b) :
    (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) * 82 ^ ((4 * (n * n)) ^ 2) ≤
      ((3 : ℝ) ^ b) ^ (((n : ℝ) ^ 2 / 12 - 2 * n) - Dn n / 20) := by
  set E : ℝ := ((n : ℝ) ^ 2 / 12 - 2 * n) - Dn n / 20 with hE
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hbR : 1176 * ((n : ℝ) * n) ≤ b := by exact_mod_cast hb
  have hEv : E = (7 * (n : ℝ) ^ 2 - 243 * n) / 120 := by
    rw [hE]
    unfold Dn
    ring
  have hE0 : 0 ≤ E := by
    rw [hEv]
    apply div_nonneg _ (by norm_num)
    nlinarith
  have h82 : ((82 : ℝ) ^ ((4 * (n * n)) ^ 2)) ^ 5 ≤ (3 : ℝ) ^ (321 * (n * n) * (n * n)) := by
    rw [← pow_mul, show (4 * (n * n)) ^ 2 * 5 = 80 * ((n * n) * (n * n)) by ring,
      pow_mul (82 : ℝ) 80, show 321 * (n * n) * (n * n) = 321 * ((n * n) * (n * n)) by ring,
      pow_mul (3 : ℝ) 321]
    exact pow_le_pow_left₀ (by norm_num) (by set_option exponentiation.threshold 400 in norm_num) _
  have hexp : ((5 * (107 * (n * n) * (3 * n) + 50 * n) + 321 * (n * n) * (n * n) : ℕ) : ℝ) ≤
      b * (5 * E) := by
    push_cast
    have h1 : 1176 * ((n : ℝ) * n) * (5 * E) ≤ b * (5 * E) :=
      mul_le_mul_of_nonneg_right hbR (by linarith)
    rw [hEv] at h1 ⊢
    have h3 : 1000 * ((n : ℝ) * (n * n)) ≤ n * (n * (n * n)) :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    have h4 : 1000 * (n : ℝ) ≤ n * n := mul_le_mul_of_nonneg_right hnR (by positivity)
    have h5 : 1000 * ((n : ℝ) * n) ≤ n * (n * n) := mul_le_mul_of_nonneg_right hnR (by positivity)
    nlinarith
  have hL : ((3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) * 82 ^ ((4 * (n * n)) ^ 2)) ^ 5 ≤
      (((3 : ℝ) ^ b) ^ E) ^ 5 := by
    rw [mul_pow]
    calc ((3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n)) ^ 5 * (82 ^ ((4 * (n * n)) ^ 2)) ^ 5
        ≤ ((3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n)) ^ 5 *
            (3 : ℝ) ^ (321 * (n * n) * (n * n)) :=
          mul_le_mul_of_nonneg_left h82 (by positivity)
      _ = (3 : ℝ) ^ (((5 * (107 * (n * n) * (3 * n) + 50 * n) +
            321 * (n * n) * (n * n) : ℕ) : ℝ)) := by
          rw [rpow_natCast, ← pow_mul, ← pow_add]
          ring
      _ ≤ (3 : ℝ) ^ ((b : ℝ) * (5 * E)) := rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (((3 : ℝ) ^ b) ^ E) ^ 5 := by
          rw [← rpow_natCast (((3 : ℝ) ^ b) ^ E) 5, ← rpow_mul (by positivity),
            ← rpow_natCast (3 : ℝ) b, ← rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hL

/-- **G2**, sharp G1: `1176 n² ≤ b`, `n ≥ 1000`. -/
theorem dsum_le_sharp {n b : ℕ} (hn : 1000 ≤ n) (hn' : n < 3 ^ 24) (hb : 1176 * (n * n) ≤ b)
    (a' : Fin n → ℤ) (Q : Fin n → ℕ) (hQ : ∀ i, 0 < Q i)
    (hcop : ∀ i, IsCoprime (a' i) (Q i : ℤ))
    (hQb : ∀ i : Fin n, (3 ^ b) ^ (n - (i.1 + 1)) ≤ Q i ∧ Q i ≤ (3 ^ b) ^ (n - (i.1 + 1) + 2)) :
    ‖dsum n (3 ^ b) (fun i => (a' i : ℝ) / Q i)‖ ≤ ((3 : ℝ) ^ b) ^ 2 / 82 :=
  dsum_le_gen (by omega) hn' (by nlinarith)
    (fun Q' hQ' => prod_axis_sharp (by omega) (one_le_pow₀ (by norm_num)) Q' hQ')
    (final_numeric_sharp hn hb) a' Q hQ hcop hQb

end CollatzPosDens.Level.KorobovProof
