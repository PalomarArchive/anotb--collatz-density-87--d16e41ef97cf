module

public import Level.FormA.Exp
public import Level.FormA.Count

/-!
# The covering theorem

`cover_of_windowBound`: if the window sums at every conductor `3^t` with `m + 2 ≤ t ≤ q + m + 1`
are bounded by `δ m · L` (`WindowBound t L (δ m)`, blocks `m = 1, …, s-2`), and
`∏_{m=1}^{s-2} (3 δ_m) < L / (6 · 3^q)`, then every residue `y mod 3^q` is hit:
there is a tuple `x` in the windows with `numer x ≡ 3^s · y [ZMOD 3^(q+s)]`.

Proof. With `Q = q + s`, `F x = ∑ coef_i 2^{x_i}` (`numer x = F x - 3^(s-1)`)
and `T = 3^(s-1) + 3^s y`:
`3^Q N(y) = ∑_{c < 3^Q} ∑_x e3 Q (c (F x - T))`. The `c` divisible by `3^q` give
`3^s #{valid x} ≥ 3^s L (L/3)^(s-2) (L/6)` (`card_valid_ge`). For the other `c` the sum factors
over the blocks; blocks `1..s-2` are bounded by `WindowBound` after removing the `3`-part of `c`
(`e3_pow_mul`), and the last two blocks by Parseval and `2ab ≤ a² + b²`, giving
`(∏ δ_m) L^(s-2) 3^Q L`. The criterion makes the first term larger.
-/

@[expose] public section

open Finset Complex

namespace CollatzPosDens.Level.DesignP

/-- Window-sum bound at conductor `3^t`, window length exactly `L`. -/
def WindowBound (t L : ℕ) (δ : ℝ) : Prop :=
  ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → ∀ x₀ : ℕ, ‖∑ x ∈ Finset.Ico x₀ (x₀ + L), e3 t (a * 2 ^ x)‖ ≤ δ * L

/-- Design P coefficients for `x : Fin (k+2) → ℕ`: `1` on the last coordinate, `-3^(k-i)` on
coordinate `i ≤ k`. -/
def coef (k : ℕ) (i : Fin (k + 2)) : ℤ := if (i : ℕ) = k + 1 then 1 else -(3 ^ (k - (i : ℕ)))

theorem coef_last (k : ℕ) : coef k (Fin.last (k + 1)) = 1 := by simp [coef]

theorem coef_castSucc (k : ℕ) (i : Fin (k + 1)) :
    coef k (Fin.castSucc i) = -(3 ^ (k - (i : ℕ))) := by
  have h : (i : ℕ) ≠ k + 1 := by omega
  simp [coef, h]

theorem numer_eq (k : ℕ) (x : Fin (k + 2) → ℕ) :
    numer x = ∑ i, coef k i * 2 ^ x i - 3 ^ (k + 1) := by
  rw [Fin.sum_univ_castSucc, coef_last, numer, sumS_eq]
  have h : ∀ i : Fin (k + 1), coef k (Fin.castSucc i) * 2 ^ x (Fin.castSucc i) =
      -((3 : ℤ) ^ (k + 1 - 1 - (i : ℕ)) * 2 ^ Fin.init x i) := by
    intro i
    rw [coef_castSucc, show k + 1 - 1 - (i : ℕ) = k - i by omega]
    simp [Fin.init]
  rw [sum_congr rfl fun i _ => h i, sum_neg_distrib]
  ring

/-- The block sums `S_i(c) = ∑_{X ∈ I_{i+1}} e3 Q (c coef_i 2^X)`. -/
noncomputable def blk (Q L k c : ℕ) (i : Fin (k + 2)) : ℂ :=
  ∑ X ∈ win (k + 2) L i, e3 Q ((c : ℤ) * coef k i * 2 ^ X)

/-- The sum over the box factors over the blocks. -/
theorem sum_box_eq (Q L k c : ℕ) (T : ℤ) :
    ∑ x ∈ Fintype.piFinset (win (k + 2) L), e3 Q ((c : ℤ) * (∑ i, coef k i * 2 ^ x i - T)) =
      e3 Q (-((c : ℤ) * T)) * ∏ i, blk Q L k c i := by
  simp only [blk]
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← e3_sum, ← e3_add]
  congr 1
  rw [mul_sub, mul_sum]
  simp only [mul_assoc]
  ring

/-- Orthogonality summed over the box: the total is `3^Q · N`. -/
theorem sum_total_eq (Q L k : ℕ) (T : ℤ) :
    ∑ c ∈ range (3 ^ Q), ∑ x ∈ Fintype.piFinset (win (k + 2) L),
        e3 Q ((c : ℤ) * (∑ i, coef k i * 2 ^ x i - T)) =
      (3 ^ Q : ℂ) * #{x ∈ Fintype.piFinset (win (k + 2) L) |
        (3 : ℤ) ^ Q ∣ ∑ i, coef k i * 2 ^ x i - T} := by
  rw [sum_comm]
  simp only [sum_range_e3_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The `c` divisible by `3^q`. -/
theorem filter_dvd_range (q r : ℕ) :
    (range (3 ^ (q + r))).filter (fun c => 3 ^ q ∣ c) =
      (range (3 ^ r)).image (fun c' => 3 ^ q * c') := by
  ext c
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hc, c', rfl⟩
    refine ⟨c', ?_, rfl⟩
    rw [pow_add] at hc
    exact Nat.lt_of_mul_lt_mul_left hc
  · rintro ⟨c', hc', rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hc' (by positivity)

/-- **Main term.** -/
theorem sum_main_eq (q k L : ℕ) (T : ℤ) (hT : (3 : ℤ) ^ (k + 2) ∣ T - 3 ^ (k + 1)) :
    ∑ c ∈ (range (3 ^ (q + (k + 2)))).filter (fun c => 3 ^ q ∣ c),
        ∑ x ∈ Fintype.piFinset (win (k + 2) L),
          e3 (q + (k + 2)) ((c : ℤ) * (∑ i, coef k i * 2 ^ x i - T)) =
      (3 ^ (k + 2) : ℂ) *
        #{x ∈ Fintype.piFinset (win (k + 2) L) | (3 : ℤ) ^ (k + 2) ∣ numer x} := by
  rw [filter_dvd_range, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
    sum_comm]
  have h1 : ∀ x : Fin (k + 2) → ℕ, ∀ c' ∈ range (3 ^ (k + 2)),
      e3 (q + (k + 2)) (((3 ^ q * c' : ℕ) : ℤ) * (∑ i, coef k i * 2 ^ x i - T)) =
        e3 (k + 2) ((c' : ℤ) * (∑ i, coef k i * 2 ^ x i - T)) := by
    intro x c' _
    rw [← e3_pow_mul (add_comm q (k + 2))]
    push_cast
    ring_nf
  have h2 : ∀ x : Fin (k + 2) → ℕ,
      ((3 : ℤ) ^ (k + 2) ∣ ∑ i, coef k i * 2 ^ x i - T ↔ (3 : ℤ) ^ (k + 2) ∣ numer x) := by
    intro x
    rw [numer_eq, show ∑ i, coef k i * 2 ^ x i - T =
      (∑ i, coef k i * 2 ^ x i - 3 ^ (k + 1)) - (T - 3 ^ (k + 1)) by ring]
    exact dvd_sub_left hT
  simp only [sum_congr rfl (h1 _), sum_range_e3_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_congr fun x _ => h2 x]

/-- Bound for one of the blocks `1..k` at a `c` not divisible by `3^q`. -/
theorem norm_blk_le {q k L c : ℕ} {δ : ℕ → ℝ}
    (hW : ∀ m ∈ Icc 1 k, ∀ t, m + 2 ≤ t → t ≤ q + m + 1 → WindowBound t L (δ m))
    (hc0 : c ≠ 0) (hcq : ¬ 3 ^ q ∣ c) (j : Fin k) :
    ‖blk (q + (k + 2)) L k c (Fin.castSucc (Fin.castSucc j))‖ ≤ δ ((j : ℕ) + 1) * L := by
  obtain ⟨e, c', hc', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc0 3 (by norm_num)
  have he : e < q := by
    by_contra h
    exact hcq (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 (show q ≤ e by omega)) _)
  have hj := j.isLt
  simp only [blk, coef_castSucc, Fin.val_castSucc, win]
  have hterm : ∀ X : ℕ, e3 (q + (k + 2)) (((3 ^ e * c' : ℕ) : ℤ) * -(3 ^ (k - (j : ℕ))) * 2 ^ X) =
      e3 (q + 2 + j - e) (-(c' : ℤ) * 2 ^ X) := by
    intro X
    rw [show ((3 ^ e * c' : ℕ) : ℤ) * -(3 ^ (k - (j : ℕ))) * 2 ^ X =
      3 ^ (e + (k - (j : ℕ))) * (-(c' : ℤ) * 2 ^ X) by push_cast; ring,
      e3_pow_mul (show q + (k + 2) = (q + 2 + j - e) + (e + (k - (j : ℕ))) by omega)]
  simp only [hterm]
  rw [show ((j : ℕ) + 2) * L = ((j : ℕ) + 1) * L + L by ring]
  refine hW ((j : ℕ) + 1) (mem_Icc.2 ⟨by omega, by omega⟩) (q + 2 + j - e) (by omega) (by omega)
    (-(c' : ℤ)) ?_ _
  rw [Int.dvd_neg]
  exact_mod_cast hc'

/-- `∑ a b ≤ C` when `∑ a² = ∑ b² = C` (from `2ab ≤ a² + b²`). -/
theorem sum_mul_le_of_sum_sq {s : Finset ℕ} (a b : ℕ → ℝ) {C : ℝ} (ha : ∑ c ∈ s, a c ^ 2 = C)
    (hb : ∑ c ∈ s, b c ^ 2 = C) : ∑ c ∈ s, a c * b c ≤ C := by
  have h : ∑ c ∈ s, a c * b c ≤ ∑ c ∈ s, (a c ^ 2 + b c ^ 2) / 2 :=
    sum_le_sum fun c _ => by nlinarith [two_mul_le_add_sq (a c) (b c)]
  rw [← sum_div, sum_add_distrib, ha, hb] at h
  linarith

/-- **Parseval on the last two blocks.** -/
theorem sum_last_two_le {q k L : ℕ} (hLQ : L ≤ 2 * 3 ^ (q + k + 1)) :
    ∑ c ∈ range (3 ^ (q + (k + 2))),
        ‖blk (q + (k + 2)) L k c (Fin.castSucc (Fin.last k))‖ *
          ‖blk (q + (k + 2)) L k c (Fin.last (k + 1))‖ ≤ 3 ^ (q + (k + 2)) * L := by
  have hL' : L ≤ 2 * 3 ^ (q + (k + 2) - 1) := by
    rwa [show q + (k + 2) - 1 = q + k + 1 by omega]
  have hA :=
    parseval (Q := q + (k + 2)) (by omega) (u := -1) (by norm_num) (((k : ℕ) + 1) * L) L hL'
  have hB :=
    parseval (Q := q + (k + 2)) (by omega) (u := 1) (by norm_num) (((k : ℕ) + 2) * L) L hL'
  have hwA : win (k + 2) L (Fin.castSucc (Fin.last k)) = Ico ((k + 1) * L) ((k + 1) * L + L) := by
    simp only [win, Fin.val_castSucc, Fin.val_last]
    congr 1
    ring
  have hwB : win (k + 2) L (Fin.last (k + 1)) = Ico ((k + 2) * L) ((k + 2) * L + L) := by
    simp only [win, Fin.val_last]
    congr 1
    ring
  simp only [blk, coef_castSucc, Fin.val_last, Nat.sub_self, pow_zero, coef_last, hwA, hwB]
  exact sum_mul_le_of_sum_sq _ _ hA hB

/-- The real inequality closing the argument. -/
theorem crit_ineq {q k L : ℕ} {P : ℝ} (hL6 : 6 ∣ L) (hP : 0 ≤ P)
    (hcrit : 3 ^ k * P < (L : ℝ) / (6 * 3 ^ q)) :
    P * L ^ k * (3 ^ (q + (k + 2)) * L) <
      3 ^ (k + 2) * ((L * ((L / 3) ^ k * (L / 6)) : ℕ) : ℝ) := by
  have hL : (0 : ℝ) < L := by
    by_contra h
    push Not at h
    have h0 : (L : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_div] at hcrit
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k) hP]
  have h3 : 3 ∣ L := Nat.dvd_trans (by norm_num) hL6
  have key := mul_lt_mul_of_pos_right hcrit
    (by positivity : (0 : ℝ) < 9 * 3 ^ q * (L : ℝ) ^ (k + 1))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_div h3 (by norm_num),
    Nat.cast_div hL6 (by norm_num)]
  push_cast
  calc P * L ^ k * (3 ^ (q + (k + 2)) * L) = 3 ^ k * P * (9 * 3 ^ q * (L : ℝ) ^ (k + 1)) := by
        ring
    _ < L / (6 * 3 ^ q) * (9 * 3 ^ q * (L : ℝ) ^ (k + 1)) := key
    _ = 3 ^ (k + 2) * (L * ((L / 3) ^ k * (L / 6))) := by
        rw [div_pow]
        field_simp
        ring

theorem prod_fin_eq_prod_Icc (k : ℕ) (δ : ℕ → ℝ) :
    ∏ j : Fin k, δ ((j : ℕ) + 1) = ∏ m ∈ Icc 1 k, δ m := by
  have hI : Icc 1 k = Ico 1 (k + 1) := by
    ext
    simp only [mem_Icc, mem_Ico]
    omega
  rw [Fin.prod_univ_eq_prod_range (fun j => δ (j + 1)) k, hI, prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  exact prod_congr rfl fun j _ => by rw [add_comm]

/-- **Covering theorem** (`s = k + 2` blocks). -/
theorem cover_of_windowBound {q k L : ℕ} (δ : ℕ → ℝ) (hL6 : 6 ∣ L) (hLQ : L ≤ 2 * 3 ^ (q + k + 1))
    (hδ : ∀ m, 0 ≤ δ m)
    (hW : ∀ m ∈ Icc 1 k, ∀ t, m + 2 ≤ t → t ≤ q + m + 1 → WindowBound t L (δ m))
    (hcrit : ∏ m ∈ Icc 1 k, (3 * δ m) < (L : ℝ) / (6 * 3 ^ q)) (y : ZMod (3 ^ q)) :
    ∃ x ∈ Fintype.piFinset (win (k + 2) L),
      numer x ≡ 3 ^ (k + 2) * (y.val : ℤ) [ZMOD 3 ^ (q + (k + 2))] := by
  set Q := q + (k + 2) with hQ
  set T : ℤ := 3 ^ (k + 1) + 3 ^ (k + 2) * (y.val : ℤ) with hTdef
  set B := Fintype.piFinset (win (k + 2) L)
  set P := ∏ m ∈ Icc 1 k, δ m with hPdef
  have hP : 0 ≤ P := prod_nonneg fun m _ => hδ m
  have hcrit' : 3 ^ k * P < (L : ℝ) / (6 * 3 ^ q) := by
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hcrit
    exact hcrit
  -- the integrand
  set g : ℕ → (Fin (k + 2) → ℕ) → ℂ := fun c x => e3 Q ((c : ℤ) * (∑ i, coef k i * 2 ^ x i - T))
  set N := #{x ∈ B | (3 : ℤ) ^ Q ∣ ∑ i, coef k i * 2 ^ x i - T}
  set V := #{x ∈ B | (3 : ℤ) ^ (k + 2) ∣ numer x}
  have htot : ∑ c ∈ range (3 ^ Q), ∑ x ∈ B, g c x = (3 ^ Q : ℂ) * N := sum_total_eq Q L k T
  have hmain : ∑ c ∈ (range (3 ^ Q)).filter (fun c => 3 ^ q ∣ c), ∑ x ∈ B, g c x =
      (3 ^ (k + 2) : ℂ) * V :=
    sum_main_eq q k L T ⟨(y.val : ℤ), by rw [hTdef]; ring⟩
  set R := ∑ c ∈ (range (3 ^ Q)).filter (fun c => ¬ 3 ^ q ∣ c), ∑ x ∈ B, g c x with hRdef
  have hsplit := sum_filter_add_sum_filter_not (range (3 ^ Q)) (fun c => 3 ^ q ∣ c)
    (fun c => ∑ x ∈ B, g c x)
  rw [htot, hmain] at hsplit
  -- bound on the rest
  have hR : ‖R‖ ≤ P * L ^ k * (3 ^ Q * L) := by
    have hc : ∀ c ∈ (range (3 ^ Q)).filter (fun c => ¬ 3 ^ q ∣ c),
        ‖∑ x ∈ B, g c x‖ ≤ P * L ^ k *
          (‖blk Q L k c (Fin.castSucc (Fin.last k))‖ * ‖blk Q L k c (Fin.last (k + 1))‖) := by
      intro c hc
      rw [mem_filter] at hc
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hc.2 (dvd_zero _)
      rw [sum_box_eq, norm_mul, norm_e3, one_mul, norm_prod, Fin.prod_univ_castSucc,
        Fin.prod_univ_castSucc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ∏ j : Fin k, ‖blk Q L k c (Fin.castSucc (Fin.castSucc j))‖
          ≤ ∏ j : Fin k, (δ ((j : ℕ) + 1) * L) :=
            prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_blk_le hW hc0 hc.2 j
        _ = P * L ^ k := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_fin_eq_prod_Icc]
    calc ‖R‖ ≤ ∑ c ∈ (range (3 ^ Q)).filter (fun c => ¬ 3 ^ q ∣ c), ‖∑ x ∈ B, g c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ c ∈ (range (3 ^ Q)).filter (fun c => ¬ 3 ^ q ∣ c), P * L ^ k *
            (‖blk Q L k c (Fin.castSucc (Fin.last k))‖ * ‖blk Q L k c (Fin.last (k + 1))‖) :=
          sum_le_sum hc
      _ ≤ ∑ c ∈ range (3 ^ Q), P * L ^ k *
            (‖blk Q L k c (Fin.castSucc (Fin.last k))‖ * ‖blk Q L k c (Fin.last (k + 1))‖) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ =>
            mul_nonneg (mul_nonneg hP (by positivity)) (by positivity)
      _ = P * L ^ k * ∑ c ∈ range (3 ^ Q),
            (‖blk Q L k c (Fin.castSucc (Fin.last k))‖ * ‖blk Q L k c (Fin.last (k + 1))‖) :=
          (mul_sum _ _ _).symm
      _ ≤ P * L ^ k * (3 ^ Q * L) :=
          mul_le_mul_of_nonneg_left (sum_last_two_le hLQ) (mul_nonneg hP (by positivity))
  -- R is real: R = 3^Q N - 3^(k+2) V
  have hRval : R = (((3 : ℝ) ^ Q * N - 3 ^ (k + 2) * V : ℝ) : ℂ) := by
    rw [hRdef, eq_sub_of_add_eq' hsplit]
    push_cast
    ring
  have hRge : (3 : ℝ) ^ (k + 2) * V - 3 ^ Q * N ≤ ‖R‖ := by
    rw [hRval, Complex.norm_real, Real.norm_eq_abs, ← abs_neg]
    exact le_trans (le_of_eq (by ring)) (le_abs_self _)
  have hV : ((L * ((L / 3) ^ k * (L / 6)) : ℕ) : ℝ) ≤ V := by
    exact_mod_cast card_valid_ge hL6 k
  have hcr := crit_ineq hL6 hP hcrit'
  have hNpos : (0 : ℝ) < (3 : ℝ) ^ Q * N := by
    have h3 : (0 : ℝ) ≤ 3 ^ (k + 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hV h3]
  have hN : 0 < N := by
    have : (0 : ℝ) < N := pos_of_mul_pos_right hNpos (by positivity)
    exact_mod_cast this
  obtain ⟨x, hx⟩ := card_pos.1 hN
  rw [mem_filter] at hx
  refine ⟨x, hx.1, ?_⟩
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  convert hx.2 using 1
  rw [numer_eq, hTdef]
  ring

end CollatzPosDens.Level.DesignP
