module

public import Level.KorobovProof.Iter
public import Level.KorobovProof.Shift
public import Level.FormA.Cover
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# G1, G2: the Fourier gain and the high-conductor window

Reconstruction §5, crude version (the blueprint's half-range axes) at `k = 4n²`, `r = 3n`.

* `axis_le`, `prod_axis_le`: under (5), axis `d = j+1` with `2d ≥ n+1` has
  `min(kX^d, √Q + kX^d/√Q) ≤ (k+1) X^((3d-n)/2)`, and the product is at most
  `(k+1)^n X^(D - n(n-2)/16)`.
* `rho_pow_le`, `rho_pow_ge`: `1/512 ≤ ρ^(3n) ≤ 1/20` (from `e^3 > 20`, `e^6 < 512`).
* `dsum_le_gen`, `dsum_le`: for `120 ≤ n < 3^24`, `2000 n² ≤ b`, `X = 3^b` and (5),
  `|S| ≤ X²/82`.
* `window_high`: for `n = ⌊(t-1)/b⌋`, `3b + 12 ≤ ℓ` and any bound `|S| ≤ X²/82` at degree `n`,
  `WindowBound t (2·3^ℓ) (1/81)`.

This file has the crude G1 (half-range axes). The sharp G1 (middle axes, `g(z)`) is in
`Sharp.lean`.
-/

@[expose] public section

open Finset Real
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

open DesignP

/-! ### Exponential numerics -/

theorem exp_three_ge : (20 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  have := pow_le_pow_left₀ (by norm_num) h.le 3
  norm_num at this ⊢
  linarith

theorem exp_six_le : Real.exp 6 ≤ 512 := by
  have h := Real.exp_one_lt_d9
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h6]
  have := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 6
  norm_num at this ⊢
  linarith

theorem rho_pow_le {n : ℕ} (hn : 1 ≤ n) : rho n ^ (3 * n) ≤ 1 / 20 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : rho n ≤ Real.exp (-(1 / n)) := by
    unfold rho
    exact Real.one_sub_le_exp_neg _
  calc rho n ^ (3 * n) ≤ Real.exp (-(1 / n)) ^ (3 * n) := pow_le_pow_left₀ (rho_nonneg hn) h1 _
    _ = Real.exp (-3) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
    _ = 1 / Real.exp 3 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) exp_three_ge

theorem rho_pow_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 512 ≤ rho n ^ (3 * n) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 1 := by linarith
  have h1 : Real.exp (-(1 / ((n : ℝ) - 1))) ≤ rho n := by
    have := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
    have hr : rho n = 1 / (1 / ((n : ℝ) - 1) + 1) := by
      unfold rho
      field_simp
      ring
    rw [hr, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) this
  calc (1 : ℝ) / 512 ≤ 1 / Real.exp 6 := one_div_le_one_div_of_le (Real.exp_pos 6) exp_six_le
    _ = Real.exp (-6) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-(1 / ((n : ℝ) - 1))) ^ (3 * n) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        push_cast
        rw [show 3 * (n : ℝ) * -(1 / ((n : ℝ) - 1)) = -(3 * n / (n - 1)) by ring,
          neg_le_neg_iff, div_le_iff₀ hd]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
    _ ≤ rho n ^ (3 * n) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _

/-! ### G1: the product over the axes -/

/-- The exponent of axis `j` (degree `j + 1`). -/
noncomputable def ax (n j : ℕ) : ℝ :=
  (j + 1 : ℝ) - if n + 1 ≤ 2 * (j + 1) then ((n : ℝ) - (j + 1)) / 2 else 0

theorem axis_le {n k j : ℕ} (hj : j < n) {X : ℝ} (hX : 1 ≤ X) {Q : ℕ}
    (hQlo : X ^ (n - (j + 1)) ≤ Q) (hQhi : (Q : ℝ) ≤ X ^ (n - (j + 1) + 2)) :
    min ((k : ℝ) * X ^ (j + 1)) (√(Q : ℝ) + (k : ℝ) * X ^ (j + 1) / √(Q : ℝ)) ≤
      ((k : ℝ) + 1) * X ^ ax n j := by
  have hX0 : 0 < X := by linarith
  by_cases hc : n + 1 ≤ 2 * (j + 1)
  · have hax : ax n j = (3 * ((j : ℝ) + 1) - n) / 2 := by
      simp only [ax, hc, ite_true]
      ring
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
    have hcR : (n : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast hc
    have t1 : √(Q : ℝ) ≤ X ^ ((3 * ((j : ℝ) + 1) - n) / 2) :=
      hsq_hi.trans (rpow_le_rpow_of_exponent_le hX (by linarith))
    have t2 : (k : ℝ) * X ^ (j + 1) / √(Q : ℝ) ≤ k * X ^ ((3 * ((j : ℝ) + 1) - n) / 2) := by
      rw [div_le_iff₀ (hpos.trans_le hsq_lo)]
      calc (k : ℝ) * X ^ (j + 1) =
            k * (X ^ ((3 * ((j : ℝ) + 1) - n) / 2) * X ^ (((n : ℝ) - (j + 1)) / 2)) := by
            rw [← rpow_add hX0, ← rpow_natCast]
            congr 2
            push_cast
            ring
        _ ≤ k * (X ^ ((3 * ((j : ℝ) + 1) - n) / 2) * √(Q : ℝ)) := by gcongr
        _ = _ := by ring
    calc _ ≤ √(Q : ℝ) + (k : ℝ) * X ^ (j + 1) / √(Q : ℝ) := min_le_right _ _
      _ ≤ X ^ ((3 * ((j : ℝ) + 1) - n) / 2) + k * X ^ ((3 * ((j : ℝ) + 1) - n) / 2) :=
          add_le_add t1 t2
      _ = _ := by ring
  · have hax : ax n j = (j : ℝ) + 1 := by
      simp only [ax, hc, ite_false]
      ring
    rw [hax]
    calc _ ≤ (k : ℝ) * X ^ (j + 1) := min_le_left _ _
      _ ≤ ((k : ℝ) + 1) * X ^ (j + 1) := by gcongr; linarith
      _ = _ := by
          rw [← rpow_natCast]
          push_cast
          ring_nf

theorem sum_ax_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin n, ax n j ≤ Dn n - (n : ℝ) * (n - 2) / 16 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ax n j) n]
  set g : ℕ → ℝ := fun j => if n + 1 ≤ 2 * (j + 1) then ((n : ℝ) - (j + 1)) / 2 else 0
  have hsplit : ∑ j ∈ range n, ax n j = ∑ j ∈ range n, ((j : ℝ) + 1) - ∑ j ∈ range n, g j := by
    rw [← sum_sub_distrib]
    rfl
  have hD : ∑ j ∈ range n, ((j : ℝ) + 1) = Dn n := by
    have h2 : ((∑ j ∈ range n, j : ℕ) : ℝ) * 2 = n * ((n : ℝ) - 1) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, sum_range_id_mul_two, Nat.cast_mul,
        Nat.cast_sub (by omega)]
      simp
    push_cast at h2
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    unfold Dn
    linarith
  have hg0 : ∀ j ∈ range n, 0 ≤ g j := by
    intro j hj
    have hjn : (j : ℝ) + 1 ≤ n := by
      have := mem_range.1 hj
      exact_mod_cast this
    simp only [g]
    split_ifs
    · linarith
    · exact le_refl 0
  set q := (n - 1) / 2
  have hrefl : ∑ j ∈ range n, g j = ∑ i ∈ range n, g (n - 1 - i) :=
    (sum_range_reflect g n).symm
  have hsub : ∑ i ∈ range (q + 1), g (n - 1 - i) ≤ ∑ i ∈ range n, g (n - 1 - i) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun i hi _ => hg0 _ (mem_range.2 (by have := mem_range.1 hi; omega))
  have hval : ∀ i ∈ range (q + 1), g (n - 1 - i) = (i : ℝ) / 2 := by
    intro i hi
    have hi' : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hc : n + 1 ≤ 2 * (n - 1 - i + 1) := by omega
    simp only [g, hc, ite_true]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [sum_congr rfl hval] at hsub
  have hgauss : ∑ i ∈ range (q + 1), (i : ℝ) / 2 = ((q : ℝ) + 1) * q / 4 := by
    rw [← sum_div]
    have h2 : ((∑ i ∈ range (q + 1), i : ℕ) : ℝ) * 2 = (q + 1 : ℕ) * (q : ℝ) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, sum_range_id_mul_two, Nat.cast_mul]
      simp
    push_cast at h2
    linarith
  have hq : (n : ℝ) ≤ 2 * q + 2 := by
    have : n ≤ 2 * q + 2 := by omega
    exact_mod_cast this
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hgl : (n : ℝ) * (n - 2) / 16 ≤ ∑ j ∈ range n, g j := by
    rw [hrefl]
    refine le_trans ?_ hsub
    rw [hgauss]
    nlinarith
  rw [hsplit, hD]
  linarith

theorem prod_axis_le {n k : ℕ} (hn : 2 ≤ n) {X : ℝ} (hX : 1 ≤ X) (Q : Fin n → ℕ)
    (hQ : ∀ i : Fin n, X ^ (n - (i.1 + 1)) ≤ Q i ∧ (Q i : ℝ) ≤ X ^ (n - (i.1 + 1) + 2)) :
    ∏ j : Fin n, min ((k : ℝ) * X ^ (j.1 + 1))
        (√(Q j : ℝ) + (k : ℝ) * X ^ (j.1 + 1) / √(Q j : ℝ)) ≤
      ((k : ℝ) + 1) ^ n * X ^ (Dn n - (n : ℝ) * (n - 2) / 16) := by
  have hX0 : 0 < X := by linarith
  calc _ ≤ ∏ j : Fin n, (((k : ℝ) + 1) * X ^ ax n j) :=
        prod_le_prod₀ (fun j _ => le_min (by positivity) (by positivity))
          fun j _ => axis_le j.2 hX (hQ j).1 (hQ j).2
    _ = ((k : ℝ) + 1) ^ n * X ^ (∑ j : Fin n, ax n j) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, rpow_sum_of_pos hX0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX (sum_ax_le hn))
        (by positivity)

/-! ### G2: the double sum -/

theorem final_numeric {n b : ℕ} (hn : 120 ≤ n) (hb : 2000 * (n * n) ≤ b) :
    (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) * 82 ^ ((4 * (n * n)) ^ 2) ≤
      ((3 : ℝ) ^ b) ^ ((n : ℝ) * (n - 2) / 16 - Dn n / 20) := by
  have h82 : (82 : ℝ) ^ ((4 * (n * n)) ^ 2) ≤ 3 ^ (66 * (n * n) * (n * n)) := by
    rw [show (4 * (n * n)) ^ 2 = 8 * (2 * (n * n) * (n * n)) by ring, pow_mul (82 : ℝ) 8,
      show 66 * (n * n) * (n * n) = 33 * (2 * (n * n) * (n * n)) by ring, pow_mul (3 : ℝ) 33]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hnR : (120 : ℝ) ≤ n := by exact_mod_cast hn
  have hbR : 2000 * ((n : ℝ) * n) ≤ b := by exact_mod_cast hb
  calc (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) * 82 ^ ((4 * (n * n)) ^ 2)
      ≤ (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) * 3 ^ (66 * (n * n) * (n * n)) := by gcongr
    _ = (3 : ℝ) ^ (((107 * (n * n) * (3 * n) + 50 * n + 66 * (n * n) * (n * n) : ℕ) : ℝ)) := by
        rw [rpow_natCast]
        simp only [pow_add]
    _ ≤ (3 : ℝ) ^ ((b : ℝ) * ((n : ℝ) * (n - 2) / 16 - Dn n / 20)) := by
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        unfold Dn
        push_cast
        have hs : (n : ℝ) * (n - 2) / 16 - n * (n + 1) / 2 / 20 = n * (3 * n - 12) / 80 := by ring
        rw [hs]
        have hs0 : (0 : ℝ) ≤ n * (3 * n - 12) / 80 := by
          apply div_nonneg _ (by norm_num)
          nlinarith
        calc (107 * ((n : ℝ) * n) * (3 * n) + 50 * n + 66 * (n * n) * (n * n))
            ≤ 2000 * ((n : ℝ) * n) * (n * (3 * n - 12) / 80) := by
              have h1 : 120 * (n : ℝ) ≤ n * n := mul_le_mul_of_nonneg_right hnR (by positivity)
              have h2 : 120 * ((n : ℝ) * n) ≤ n * (n * n) :=
                mul_le_mul_of_nonneg_right hnR (by positivity)
              have h3 : 120 * ((n : ℝ) * (n * n)) ≤ n * (n * (n * n)) :=
                mul_le_mul_of_nonneg_right hnR (by positivity)
              linarith
          _ ≤ b * (n * (3 * n - 12) / 80) := mul_le_mul_of_nonneg_right hbR hs0
    _ = _ := by
        rw [← rpow_natCast (3 : ℝ) b, ← rpow_mul (by norm_num)]

/-- **G2**, for any axis saving `s`: if the axis product is at most `(k+1)^n X^(D - s)` and the
constants fit into `X^(s - D/20)`, then `|S| ≤ X²/82`. -/
theorem dsum_le_gen {n b : ℕ} {s : ℝ} (hn : 120 ≤ n) (hn' : n < 3 ^ 24) (hbl : 13312 * n ≤ b)
    (hprodQ : ∀ Q : Fin n → ℕ, (∀ i : Fin n, ((3 : ℝ) ^ b) ^ (n - (i.1 + 1)) ≤ Q i ∧
        (Q i : ℝ) ≤ ((3 : ℝ) ^ b) ^ (n - (i.1 + 1) + 2)) →
      ∏ j : Fin n, min (((4 * (n * n) : ℕ) : ℝ) * ((3 : ℝ) ^ b) ^ (j.1 + 1))
          (√(Q j : ℝ) + ((4 * (n * n) : ℕ) : ℝ) * ((3 : ℝ) ^ b) ^ (j.1 + 1) / √(Q j : ℝ)) ≤
        (((4 * (n * n) : ℕ) : ℝ) + 1) ^ n * ((3 : ℝ) ^ b) ^ (Dn n - s))
    (hnum : (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) * 82 ^ ((4 * (n * n)) ^ 2) ≤
      ((3 : ℝ) ^ b) ^ (s - Dn n / 20))
    (a' : Fin n → ℤ) (Q : Fin n → ℕ) (hQ : ∀ i, 0 < Q i)
    (hcop : ∀ i, IsCoprime (a' i) (Q i : ℤ))
    (hQb : ∀ i : Fin n, (3 ^ b) ^ (n - (i.1 + 1)) ≤ Q i ∧ Q i ≤ (3 ^ b) ^ (n - (i.1 + 1) + 2)) :
    ‖dsum n (3 ^ b) (fun i => (a' i : ℝ) / Q i)‖ ≤ ((3 : ℝ) ^ b) ^ 2 / 82 := by
  have hk1 : 1 ≤ 4 * (n * n) := by nlinarith
  have hX1 : (1 : ℝ) ≤ (3 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hX0 : (0 : ℝ) < (3 : ℝ) ^ b := by linarith
  have hnR : (120 : ℝ) ≤ n := by exact_mod_cast hn
  -- inequality (1)
  have hDS := double_sum_bound (k := 4 * (n * n)) (X := 3 ^ b) hk1 a' Q hQ hcop
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hDS
  -- iteration (3) at `r = 3n`
  have hlen : (6 * n : ℝ) ≤ ((3 ^ b : ℕ) : ℝ) ^ (rho n ^ (3 * n) / n) := by
    have hρ := rho_pow_ge (n := n) (by omega)
    have hb' : (26 : ℝ) ≤ (b : ℝ) * (rho n ^ (3 * n) / n) := by
      have hbR : 13312 * (n : ℝ) ≤ b := by exact_mod_cast hbl
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg b)
      linarith
    have h6 : (6 * n : ℝ) ≤ (3 : ℝ) ^ (26 : ℝ) := by
      rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, rpow_natCast]
      have : 6 * n ≤ 3 ^ 26 := by omega
      exact_mod_cast this
    calc (6 * n : ℝ) ≤ (3 : ℝ) ^ (26 : ℝ) := h6
      _ ≤ (3 : ℝ) ^ ((b : ℝ) * (rho n ^ (3 * n) / n)) :=
          rpow_le_rpow_of_exponent_le (by norm_num) hb'
      _ = _ := by
          push_cast
          rw [← rpow_natCast (3 : ℝ) b, ← rpow_mul (by norm_num)]
  have hJ := iter (n := n) (by omega) (3 * n) (3 ^ b) (Nat.one_le_pow _ _ (by norm_num)) hlen
  rw [show n * n + 3 * n * n = 4 * (n * n) by ring] at hJ
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hJ
  -- the product
  have hprod := hprodQ Q fun i =>
    ⟨by exact_mod_cast (hQb i).1, by exact_mod_cast (hQb i).2⟩
  -- constants
  have hC := Cst_le hn hn' (3 * n) le_rfl
  have hk3 : (((4 * (n * n) : ℕ) : ℝ) + 1) ^ n ≤ (3 : ℝ) ^ (50 * n) := by
    have h1 : n * n < 3 ^ 24 * 3 ^ 24 := Nat.mul_lt_mul'' hn' hn'
    have : 4 * (n * n) + 1 ≤ 3 ^ 50 := by
      have : 3 ^ 24 * 3 ^ 24 * 9 = 3 ^ 50 := by norm_num
      omega
    calc (((4 * (n * n) : ℕ) : ℝ) + 1) ^ n ≤ ((3 : ℝ) ^ 50) ^ n :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) n
      _ = (3 : ℝ) ^ (50 * n) := by rw [← pow_mul]
  have hρ := rho_pow_le (n := n) (by omega)
  have hD0 : 0 ≤ Dn n := by unfold Dn; positivity
  set X : ℝ := (3 : ℝ) ^ b with hXdef
  set k : ℕ := 4 * (n * n) with hkdef
  have hXk : ∀ j : ℕ, 0 ≤ (k : ℝ) * X ^ j := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hX0.le _)
  have hXr : ∀ e : ℝ, 0 ≤ X ^ e := fun e => (rpow_pos_of_pos hX0 e).le
  -- combine
  have hE : (X : ℝ) ^ (2 * k * (k - 1)) * X ^ (2 * (k : ℝ) - Dn n + Dn n / 20) *
      X ^ (Dn n - s) =
      X ^ ((2 * k ^ 2 : ℕ) : ℝ) / X ^ (s - Dn n / 20) := by
    rw [← rpow_natCast X (2 * k * (k - 1)), ← rpow_add hX0, ← rpow_add hX0, ← rpow_sub hX0]
    congr 1
    have hk : (((2 * k * (k - 1) : ℕ)) : ℝ) = 2 * (k : ℝ) * (k - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hk]
    push_cast
    ring
  have he : 2 * (k : ℝ) - Dn n + Dn n * rho n ^ (3 * n) ≤ 2 * (k : ℝ) - Dn n + Dn n / 20 := by
    have := mul_le_mul_of_nonneg_left hρ hD0
    linarith
  have hmain : ‖dsum n (3 ^ b) (fun i => (a' i : ℝ) / Q i)‖ ^ (k ^ 2) ≤
      (X ^ 2 / 82) ^ (k ^ 2) := by
    calc _ ≤ X ^ (2 * k * (k - 1)) * (vinoJ n k (3 ^ b) : ℝ) *
          ∏ j, min ((k : ℝ) * X ^ (j.1 + 1))
            (√(Q j : ℝ) + (k : ℝ) * X ^ (j.1 + 1) / √(Q j : ℝ)) := hDS
      _ ≤ X ^ (2 * k * (k - 1)) *
            (Cst n (3 * n) * X ^ (2 * (k : ℝ) - Dn n + Dn n * rho n ^ (3 * n))) *
            (((k : ℝ) + 1) ^ n * X ^ (Dn n - s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ (pow_nonneg hX0.le _)) hprod
            (prod_nonneg fun j _ => le_min (hXk _)
              (add_nonneg (sqrt_nonneg _) (div_nonneg (hXk _) (sqrt_nonneg _))))
            (mul_nonneg (pow_nonneg hX0.le _) (mul_nonneg (Cst_nonneg n _) (hXr _)))
      _ ≤ X ^ (2 * k * (k - 1)) *
            ((3 : ℝ) ^ (107 * (n * n) * (3 * n)) * X ^ (2 * (k : ℝ) - Dn n + Dn n / 20)) *
            ((3 : ℝ) ^ (50 * n) * X ^ (Dn n - s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul hC (rpow_le_rpow_of_exponent_le hX1 he) (hXr _) (by positivity))
              (pow_nonneg hX0.le _))
            (mul_le_mul_of_nonneg_right hk3 (hXr _))
            (mul_nonneg (by positivity) (hXr _))
            (mul_nonneg (pow_nonneg hX0.le _) (mul_nonneg (by positivity) (hXr _)))
      _ = (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) *
            (X ^ (2 * k * (k - 1)) * X ^ (2 * (k : ℝ) - Dn n + Dn n / 20) *
              X ^ (Dn n - s)) := by
          rw [pow_add]
          ring
      _ = (3 : ℝ) ^ (107 * (n * n) * (3 * n) + 50 * n) *
            (X ^ ((2 * k ^ 2 : ℕ) : ℝ) / X ^ (s - Dn n / 20)) := by
          rw [hE]
      _ ≤ X ^ ((2 * k ^ 2 : ℕ) : ℝ) / 82 ^ (k ^ 2) := by
          have hpos := rpow_pos_of_pos hX0 (s - Dn n / 20)
          have hfin := hnum
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hfin (hXr ((2 * k ^ 2 : ℕ) : ℝ))]
      _ = (X ^ 2 / 82) ^ (k ^ 2) := by
          rw [div_pow, rpow_natCast, pow_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (pow_ne_zero 2 (by omega))).1 hmain

/-- **G2**, crude G1: `2000 n² ≤ b`. -/
theorem dsum_le {n b : ℕ} (hn : 120 ≤ n) (hn' : n < 3 ^ 24) (hb : 2000 * (n * n) ≤ b)
    (a' : Fin n → ℤ) (Q : Fin n → ℕ) (hQ : ∀ i, 0 < Q i)
    (hcop : ∀ i, IsCoprime (a' i) (Q i : ℤ))
    (hQb : ∀ i : Fin n, (3 ^ b) ^ (n - (i.1 + 1)) ≤ Q i ∧ Q i ≤ (3 ^ b) ^ (n - (i.1 + 1) + 2)) :
    ‖dsum n (3 ^ b) (fun i => (a' i : ℝ) / Q i)‖ ≤ ((3 : ℝ) ^ b) ^ 2 / 82 :=
  dsum_le_gen hn hn' (by nlinarith)
    (fun Q' hQ' => prod_axis_le (by omega) (one_le_pow₀ (by norm_num)) Q' hQ')
    (final_numeric hn hb) a' Q hQ hcop hQb


/-! ### The high-conductor window -/

theorem window_high {ℓ b t : ℕ} (hb1 : 1 ≤ b) (hℓ : 3 * b + 12 ≤ ℓ) (ht : 2 ≤ t)
    (hn : 1 ≤ (t - 1) / b) (hn' : (t - 1) / b < 3 ^ 24) (hb24 : 24 * ((t - 1) / b) ≤ b)
    (hds : ∀ (a' : Fin ((t - 1) / b) → ℤ) (Q : Fin ((t - 1) / b) → ℕ), (∀ i, 0 < Q i) →
      (∀ i, IsCoprime (a' i) (Q i : ℤ)) →
      (∀ i : Fin ((t - 1) / b), (3 ^ b) ^ ((t - 1) / b - (i.1 + 1)) ≤ Q i ∧
        Q i ≤ (3 ^ b) ^ ((t - 1) / b - (i.1 + 1) + 2)) →
      ‖dsum ((t - 1) / b) (3 ^ b) (fun i => (a' i : ℝ) / Q i)‖ ≤ ((3 : ℝ) ^ b) ^ 2 / 82) :
    WindowBound t (2 * 3 ^ ℓ) (1 / 81) := by
  have hd1 := Nat.div_mul_le_self (t - 1) b
  have hd2 := Nat.lt_div_mul_add (a := t - 1) (b := b) (by omega)
  set n := (t - 1) / b with hndef
  have hbn1 : b * n < t := by
    rw [mul_comm]
    omega
  have htb : t ≤ b * (n + 1) := by
    rw [mul_add, mul_one, mul_comm]
    omega
  have hfac : n ! < 3 ^ b := by
    calc n ! ≤ n ^ n := Nat.factorial_le_pow n
      _ < (3 ^ 24) ^ n := Nat.pow_lt_pow_left hn' (by omega)
      _ = 3 ^ (24 * n) := by rw [← pow_mul]
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb24
  intro a ha x₀
  have h := window_le_of_dsum hb1 hbn1 htb hfac (σ := ((3 : ℝ) ^ b) ^ 2 / 82)
    hds ha x₀ (2 * 3 ^ ℓ)
  refine h.trans ?_
  have hX0 : (0 : ℝ) < ((3 : ℝ) ^ b) ^ 2 := by positivity
  have h3 : (3 : ℝ) ^ (b - 1) * ((3 : ℝ) ^ b) ^ 2 * 3 ^ 13 ≤ 3 ^ ℓ := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e : ((2 * 3 ^ ℓ : ℕ) : ℝ) * (((3 : ℝ) ^ b) ^ 2 / 82) / ((3 : ℝ) ^ b) ^ 2 =
      2 * (3 : ℝ) ^ ℓ / 82 := by
    push_cast
    field_simp
  have hY : 0 ≤ (3 : ℝ) ^ (b - 1) * ((3 : ℝ) ^ b) ^ 2 := by positivity
  rw [e]
  push_cast
  norm_num at h3 ⊢
  linarith

end CollatzPosDens.Level.KorobovProof
