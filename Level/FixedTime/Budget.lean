module

public import Level.FixedTime.Rows

/-!
# Fixed binary time: per-term bounds for the budget certificate

Generic, certificate-format-independent bounds on the quantities in `E_j` for `mkRow S0 r0`:
`κ_j ≤ (5300 + 21 j)/100`, radii from a square certificate, levels from below with the rational
`1/log₂ 3 > 0.6309297`, the bootstrap profile `𝔐_b` at a level `kL` from a root certificate
`D^20 ≤ kL^29` and a bit length, and the Hoeffding term.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

theorem log_111_le : Real.log 1.11 ≤ 0.105 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.105 by norm_num)
  norm_num at this ⊢; linarith

theorem rowBlocks_pow_le (S0 : ℕ) :
    ∀ i, 100 ^ i * (rowBlocks S0 (i + 1) + 9) ≤ 111 ^ i * (rowBlocks S0 1 + 9)
  | 0 => by simp
  | i + 1 => by
    have ih := rowBlocks_pow_le S0 i
    have h : 100 * (rowBlocks S0 (i + 2) + 9) ≤ 111 * (rowBlocks S0 (i + 1) + 9) := by
      show 100 * ((111 * rowBlocks S0 (i + 1) + 99) / 100 + 9) ≤ _; omega
    show 100 ^ (i + 1) * (rowBlocks S0 (i + 2) + 9) ≤ _
    calc 100 ^ (i + 1) * (rowBlocks S0 (i + 2) + 9)
        = 100 ^ i * (100 * (rowBlocks S0 (i + 2) + 9)) := by ring
      _ ≤ 100 ^ i * (111 * (rowBlocks S0 (i + 1) + 9)) := Nat.mul_le_mul_left _ h
      _ = 111 * (100 ^ i * (rowBlocks S0 (i + 1) + 9)) := by ring
      _ ≤ 111 * (111 ^ i * (rowBlocks S0 1 + 9)) := Nat.mul_le_mul_left _ ih
      _ = 111 ^ (i + 1) * (rowBlocks S0 1 + 9) := by ring

/-- `κ_j = 53 + 2 log(B_j/B_1) ≤ (5300 + 21 j)/100` for `j ≥ 1`. -/
theorem kappa_le {S0 : ℕ} (h : 2 ^ 118 ≤ rowBlocks S0 1) (j : ℕ) (hj : 1 ≤ j) :
    53 + 2 * Real.log ((rowBlocks S0 j : ℝ) / rowBlocks S0 1) ≤ (5300 + 21 * j) / 100 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hp := rowBlocks_pow_le S0 i
  have hB1 : (2 : ℝ) ^ 118 ≤ rowBlocks S0 1 := by exact_mod_cast h
  have hBB : (rowBlocks S0 1 : ℝ) ≤ rowBlocks S0 (i + 1) := by
    exact_mod_cast rowBlocks_one_le S0 (i + 1) (by omega)
  have hpR : (100 : ℝ) ^ i * ((rowBlocks S0 (i + 1) : ℝ) + 9) ≤
      111 ^ i * ((rowBlocks S0 1 : ℝ) + 9) := by exact_mod_cast hp
  set B := (rowBlocks S0 (i + 1) : ℝ) with hBd
  set B1 := (rowBlocks S0 1 : ℝ) with hB1d
  have hB10 : 0 < B1 := lt_of_lt_of_le (by positivity) hB1
  have hB0 : 0 < B := lt_of_lt_of_le hB10 hBB
  have hB : B ≤ (1.11 : ℝ) ^ i * (B1 + 9) := by
    have e : (1.11 : ℝ) ^ i = 111 ^ i / 100 ^ i := by rw [← div_pow]; norm_num
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos (show (0 : ℝ) < 100 by norm_num) i]
  have hlog : Real.log (B / B1) ≤ i * 0.105 + 9 / B1 := by
    have h1 : B / B1 ≤ (1.11 : ℝ) ^ i * ((B1 + 9) / B1) := by
      rw [div_le_iff₀ hB10, mul_assoc, div_mul_cancel₀ _ hB10.ne']
      exact hB

    have h2 := Real.log_le_log (div_pos hB0 hB10) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos (show 0 < (B1 + 9) / B1 by positivity)
    have h4 : (B1 + 9) / B1 - 1 = 9 / B1 := by field_simp; ring
    have h5 := mul_le_mul_of_nonneg_left log_111_le (Nat.cast_nonneg (α := ℝ) i)
    linarith
  have h9 : 9 / B1 ≤ 0.1 := by rw [div_le_iff₀ hB10]; linarith
  push_cast
  linarith

theorem L3_lt' : L3 < 1.5849626 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  rw [L3, Real.logb, div_lt_iff₀ (by linarith)]
  linarith

/-- Radius from a square certificate: `(5300 + 21 j) B_j < 200 m²` gives `r_j ≤ m + 1`. -/
theorem rowRadii_le_of {S0 r0 : ℕ} (h : 2 ^ 118 ≤ rowBlocks S0 1) (j m : ℕ) (hj : 1 ≤ j)
    (hc : (5300 + 21 * j) * rowBlocks S0 j < 200 * m ^ 2) : rowRadii S0 r0 j ≤ m + 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hk := kappa_le h (i + 1) hj
  show Nat.sqrt ⌊(53 + 2 * Real.log ((rowBlocks S0 (i + 1) : ℝ) / rowBlocks S0 1)) *
    rowBlocks S0 (i + 1) / 2⌋₊ + 2 ≤ m + 1
  have hB0 : (0 : ℝ) ≤ rowBlocks S0 (i + 1) := Nat.cast_nonneg _
  have hcR : ((5300 + 21 * (i + 1)) * rowBlocks S0 (i + 1) : ℝ) < 200 * m ^ 2 := by
    exact_mod_cast hc
  have hlt : (53 + 2 * Real.log ((rowBlocks S0 (i + 1) : ℝ) / rowBlocks S0 1)) *
      rowBlocks S0 (i + 1) / 2 < ((m ^ 2 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hk hB0
    push_cast at this ⊢
    linarith
  have hm : ⌊(53 + 2 * Real.log ((rowBlocks S0 (i + 1) : ℝ) / rowBlocks S0 1)) *
      rowBlocks S0 (i + 1) / 2⌋₊ < m ^ 2 := by
    have hm0 : m ^ 2 ≠ 0 := by intro h0; rw [h0] at hc; omega
    exact (Nat.floor_lt' hm0).2 hlt

  have := Nat.sqrt_lt'.2 hm
  omega

/-- Levels from below: `⌊0.6309297 (S_J − 40)⌋ − D ≤ k_{J+1}` whenever `dmax_{J+1} ≤ D`. -/
theorem rowLevels_ge_of {S0 r0 : ℕ} (J D : ℕ) (h40 : 40 ≤ sumUpTo (rowBlocks S0) J)
    (hD : dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) ≤ D) :
    (sumUpTo (rowBlocks S0) J - 40) * 6309297 / 10000000 - D ≤ rowLevels S0 r0 (J + 1) := by
  show _ ≤ ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
    dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1)
  have hF : (sumUpTo (rowBlocks S0) J - 40) * 6309297 / 10000000 ≤
      ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ := by
    apply Nat.le_floor
    have h1 := Nat.cast_div_le (α := ℝ) (m := (sumUpTo (rowBlocks S0) J - 40) * 6309297)
      (n := 10000000)
    have hc : (((sumUpTo (rowBlocks S0) J - 40 : ℕ)) : ℝ) = (sumUpTo (rowBlocks S0) J : ℝ) - 40 := by
      rw [Nat.cast_sub h40]; norm_num
    push_cast [hc] at h1
    have hS : (40 : ℝ) ≤ sumUpTo (rowBlocks S0) J := by exact_mod_cast h40
    have hL := L3_lt'
    have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
    refine le_trans h1 ?_
    rw [le_div_iff₀ hL3]
    nlinarith
  omega

/-- `B_F(b) ≤ 2^88 · 1.0868`. -/
theorem fourierPrefactor_b_le : fourierPrefactor .b ≤ 2 ^ 88 * (10868 / 10000) := by
  have h := logb_two_fourierPrefactor_mem_b.2
  have hB0 := fourierPrefactor_pos .b
  have e : fourierPrefactor .b = (2 : ℝ) ^ (Real.logb 2 (fourierPrefactor .b)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hB0).symm
  have h1 : (2 : ℝ) ^ (Real.logb 2 (fourierPrefactor .b)) ≤ (2 : ℝ) ^ ((88 : ℝ) + 3 / 25) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 25) ≤ 10868 / 10000 := by
    refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.rpow_add (by norm_num),
    show (2 : ℝ) ^ (88 : ℝ) = 2 ^ (88 : ℕ) by exact_mod_cast Real.rpow_natCast 2 88] at h1

  rw [e]
  calc (2 : ℝ) ^ (Real.logb 2 (fourierPrefactor .b)) ≤ 2 ^ 88 * 2 ^ ((3 : ℝ) / 25) := h1
    _ ≤ 2 ^ 88 * (10868 / 10000) := by gcongr

/-- The bootstrap profile at a certified level. -/
theorem mx_le_of {k kL D nb : ℕ} (hg : mxGateLevel ≤ kL) (hk : kL ≤ k) (hD : 0 < D)
    (hDk : D ^ 20 ≤ kL ^ 29) (hnb : kL < 2 ^ nb) :
    mxProfile .b k ≤ 18 * (2 ^ 88 * (10868 / 10000)) *
      (85794562 / 10 ^ 7 * (nb * (6931471808 / 10 ^ 10)) + 624902664 / 10 ^ 8) / D +
      (15000000 / 164241) / (kL : ℝ) ^ 2 := by
  have hgR : (mxGateLevel : ℝ) ≤ kL := by exact_mod_cast hg
  refine le_trans (mxProfile_antitoneOn .b hgR (by exact_mod_cast hk)) ?_
  rw [mxProfile_b, amix_b, bootW_val]
  have hg80 : (2 : ℝ) ^ 80 ≤ kL := by rw [mxGateLevel_def] at hgR; exact_mod_cast hgR
  set x : ℝ := (kL : ℝ) with hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hg80
  obtain ⟨hu0, hu⟩ := bootU_mem_Ioo
  obtain ⟨hv0, hv⟩ := bootV_mem_Ioo
  have hBF := fourierPrefactor_b_le
  have hB0 := fourierPrefactor_pos .b
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (le_trans (by norm_num) hg80)
  have hlx : Real.log x ≤ nb * (6931471808 / 10 ^ 10) := by
    have h1 : x < (2 : ℝ) ^ nb := by rw [hx]; exact_mod_cast hnb
    have h2 := Real.log_lt_log hx0 h1
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have h3 := mul_le_mul_of_nonneg_left this.le (Nat.cast_nonneg (α := ℝ) nb)
    norm_num at h3 ⊢; linarith
  have hpow : x ^ (-(((29 / 20 : ℚ) : ℝ))) ≤ 1 / D := by
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have hroot : (D : ℝ) ≤ x ^ ((29 : ℝ) / 20) := by
      refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast (x ^ ((29 : ℝ) / 20)), ← Real.rpow_mul hx0.le]
      norm_num
      rw [hx]; exact_mod_cast hDk
    rw [show (((29 / 20 : ℚ) : ℝ)) = (29 : ℝ) / 20 by push_cast; ring, Real.rpow_neg hx0.le,
      ← one_div]
    exact one_div_le_one_div_of_le hD0 hroot
  have hx2 : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
    rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [hx2]
  have hp0 : 0 ≤ x ^ (-(((29 / 20 : ℚ) : ℝ))) := Real.rpow_nonneg hx0.le _
  have hlin : bootU .b * Real.log x + bootV .b ≤
      85794562 / 10 ^ 7 * (nb * (6931471808 / 10 ^ 10)) + 624902664 / 10 ^ 8 := by
    have := mul_le_mul hu.le hlx hlx0 (by norm_num)
    norm_num at this ⊢; linarith
  have hlin0 : 0 ≤ bootU .b * Real.log x + bootV .b := by positivity
  have h1 : 18 * fourierPrefactor .b * x ^ (-(((29 / 20 : ℚ) : ℝ))) ≤
      18 * (2 ^ 88 * (10868 / 10000)) * (1 / D) := by
    have := mul_le_mul hBF hpow hp0 (by positivity)
    nlinarith
  have h2 := mul_le_mul h1 hlin hlin0 (by positivity)
  have e : 18 * (2 ^ 88 * (10868 / 10000)) * (1 / (D : ℝ)) *
      (85794562 / 10 ^ 7 * (nb * (6931471808 / 10 ^ 10)) + 624902664 / 10 ^ 8) =
      18 * (2 ^ 88 * (10868 / 10000)) *
      (85794562 / 10 ^ 7 * (nb * (6931471808 / 10 ^ 10)) + 624902664 / 10 ^ 8) / D := by ring
  have e2 : ((15000000 / 164241 : ℚ) : ℝ) * (1 / x ^ 2) = (15000000 / 164241) / x ^ 2 := by
    push_cast; ring
  rw [e2]
  linarith

/-- The Hoeffding term: `exp(−2 r_j²/B_j) ≤ (B_1/B_j)² / 2.718281828^53` for `j ≥ 1`. -/
theorem hoeffTerm_le {S0 r0 : ℕ} (h : 2 ^ 118 ≤ rowBlocks S0 1) (j : ℕ) (hj : 1 ≤ j) :
    Real.exp (-2 * (rowRadii S0 r0 j : ℝ) ^ 2 / rowBlocks S0 j) ≤
      (rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 j : ℝ) ^ 2 / 2.718281828 ^ 53 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hB1 : (2 : ℝ) ^ 118 ≤ rowBlocks S0 1 := by exact_mod_cast h
  have hBB : (rowBlocks S0 1 : ℝ) ≤ rowBlocks S0 (i + 1) := by
    exact_mod_cast rowBlocks_one_le S0 (i + 1) (by omega)
  set B := (rowBlocks S0 (i + 1) : ℝ) with hBd
  set B1 := (rowBlocks S0 1 : ℝ) with hB1d
  have hB10 : 0 < B1 := lt_of_lt_of_le (by positivity) hB1
  have hB0 : 0 < B := lt_of_lt_of_le hB10 hBB
  set κ := 53 + 2 * Real.log (B / B1) with hκ
  have hl0 : 0 ≤ Real.log (B / B1) := Real.log_nonneg (by rw [le_div_iff₀ hB10]; linarith)
  -- r > √(κB/2)
  have hr : κ * B / 2 < (rowRadii S0 r0 (i + 1) : ℝ) ^ 2 := by
    show κ * B / 2 < ((Nat.sqrt ⌊κ * B / 2⌋₊ + 2 : ℕ) : ℝ) ^ 2
    have h1 := Nat.lt_succ_sqrt' ⌊κ * B / 2⌋₊
    have h2 := Nat.lt_floor_add_one (κ * B / 2)
    have h3 : ((⌊κ * B / 2⌋₊ : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt ⌊κ * B / 2⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h1
    have h4 : ((Nat.sqrt ⌊κ * B / 2⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤ ((Nat.sqrt ⌊κ * B / 2⌋₊ + 2 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    linarith
  have hexp : -2 * (rowRadii S0 r0 (i + 1) : ℝ) ^ 2 / B ≤ -53 + -2 * Real.log (B / B1) := by
    rw [div_le_iff₀ hB0]; nlinarith
  refine le_trans (Real.exp_le_exp.2 hexp) ?_
  rw [Real.exp_add, show -2 * Real.log (B / B1) = Real.log ((B1 / B) ^ 2) by
    rw [Real.log_pow, Real.log_div hB10.ne' hB0.ne', Real.log_div hB0.ne' hB10.ne']; push_cast; ring,
    Real.exp_log (by positivity)]
  have he : 2.718281828 ^ 53 ≤ Real.exp 53 := by
    rw [show (53 : ℝ) = ((53 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 53
  rw [Real.exp_neg, div_pow, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) he

/-- The certified upper bound for `𝔐_b` at a level `≥ kL` (see `mx_le_of`). -/
noncomputable def mxU (kL D nb : ℕ) : ℝ :=
  18 * (2 ^ 88 * (10868 / 10000)) *
    (85794562 / 10 ^ 7 * (nb * (6931471808 / 10 ^ 10)) + 624902664 / 10 ^ 8) / D +
    (15000000 / 164241) / (kL : ℝ) ^ 2

theorem W_le_two_radSum (S0 r0 j : ℕ) :
    (mkRow S0 r0).W j ≤ 2 * radSum (rowRadii S0 r0) j + 1 := by
  have := dmaxOf_le_dminOf_add (rowBlocks S0) (rowRadii S0 r0) j
  show dmaxOf (rowBlocks S0) (rowRadii S0 r0) j - dminOf (rowBlocks S0) (rowRadii S0 r0) j + 1 ≤ _
  omega

/-- One propagation error from certified data: a radius-sum bound `RU`, level lower bounds
`kL ≤ k_j`, `kL' ≤ k_{j+1}` with root certificates and bit lengths. -/
theorem E_le_of {S0 r0 : ℕ} (hR : RowRange S0 r0) (j RU kL kL' D D' nb nb' : ℕ)
    (hRU : radSum (rowRadii S0 r0) j ≤ RU)
    (hk : kL ≤ rowLevels S0 r0 j) (hk' : kL' ≤ rowLevels S0 r0 (j + 1))
    (hg : mxGateLevel ≤ kL) (hg' : mxGateLevel ≤ kL')
    (hD : 0 < D) (hD' : 0 < D') (hDk : D ^ 20 ≤ kL ^ 29) (hDk' : D' ^ 20 ≤ kL' ^ 29)
    (hnb : kL < 2 ^ nb) (hnb' : kL' < 2 ^ nb') :
    (mkRow S0 r0).E j ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * RU + 1) *
      (mxU kL D nb + mxU kL' D' nb' +
        2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (j + 1) : ℝ) ^ 2 / 2.718281828 ^ 53)) := by
  have hW : ((mkRow S0 r0).W j : ℝ) ≤ 2 * RU + 1 := by
    have := (W_le_two_radSum S0 r0 j).trans (by omega : 2 * radSum (rowRadii S0 r0) j + 1 ≤ 2 * RU + 1)
    exact_mod_cast this
  have hM := mx_le_of hg hk hD hDk hnb
  have hM' := mx_le_of hg' hk' hD' hDk' hnb'
  have hH := hoeffTerm_le (r0 := r0) (rowBlocks_one_ge hR) (j + 1) (by omega)
  have hgate1 : (1 : ℝ) ≤ mxGateLevel := by rw [mxGateLevel_def]; norm_num
  have hM0 := mxProfile_nonneg .b (show (1 : ℝ) ≤ ((rowLevels S0 r0 j : ℕ) : ℝ) from
    le_trans hgate1 (by exact_mod_cast hg.trans hk))
  have hM0' := mxProfile_nonneg .b (show (1 : ℝ) ≤ ((rowLevels S0 r0 (j + 1) : ℕ) : ℝ) from
    le_trans hgate1 (by exact_mod_cast hg'.trans hk'))
  simp only [Sched.E]
  change (3 / 4 + 2 ^ (-39 : ℤ)) * ((mkRow S0 r0).W j : ℝ) *
    (mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1))) ≤ _
  have hF : (0 : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  have hX0 : 0 ≤ mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1)) := by
    have := Real.exp_nonneg (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1))
    linarith
  have hX : mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1)) ≤
      mxU kL D nb + mxU kL' D' nb' +
        2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (j + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) := by
    unfold mxU; linarith
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul hW hX hX0 (by positivity)) hF

end CollatzPosDens.Level.FixedTime
