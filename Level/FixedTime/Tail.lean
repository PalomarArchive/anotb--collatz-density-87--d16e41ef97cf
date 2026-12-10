module

public import Level.FixedTime.Budget

/-!
# Fixed binary time: the tail of the budget

A dominating sequence `Dt j = (3/4 + 2^-39) U_j (𝔐_b(k_j) + 𝔐_b(k_{j+1}) + 2 (B_1/B_{j+1})²/e^53)`
with `U_j = 2 r_0 + 1 + 44 √g_j` satisfies `E_j ≤ Dt j` and `Dt (j+1) ≤ 0.92 Dt j` for `j ≥ 1`
(uniformly on `RowRange`), so `∑_{G ≤ j < G+n} E_j ≤ 12.5 Dt G`. The three ratios:
* `√g_{j+1} ≤ 1.056 √g_j` (`gOf_succ_le`);
* `k_{I+2} ≥ 1.105 k_{I+1}` (`levels_ratio_ge`), hence `𝔐_b(k_{j+1}) ≤ 0.868 𝔐_b(k_j)`
  (`mx_decay`: `𝔐_b(1.105 x) ≤ 1.105^{-1.45} (1 + log 1.105 / log x) 𝔐_b(x)`);
* `(B_{j+1}/B_{j+2})² ≤ 1/1.11²`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- `1.105^{-29/20} ≤ 0.8655`. -/
theorem c_rpow_le : (1.105 : ℝ) ^ (-(((29 / 20 : ℚ) : ℝ))) ≤ 0.8655 := by
  have h29 : ((1.105 : ℝ) ^ (((29 / 20 : ℚ) : ℝ))) ^ (20 : ℕ) = 1.105 ^ (29 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1 : (10000 / 8655 : ℝ) ≤ (1.105 : ℝ) ^ (((29 / 20 : ℚ) : ℝ)) := by
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by positivity) ?_
    rw [h29]; norm_num
  have hp : (0 : ℝ) < (1.105 : ℝ) ^ (((29 / 20 : ℚ) : ℝ)) := by positivity
  rw [Real.rpow_neg (by norm_num)]
  rw [inv_le_comm₀ hp (by norm_num)]
  calc (0.8655 : ℝ)⁻¹ = 10000 / 8655 := by norm_num
    _ ≤ _ := h1

/-- The bootstrap profile decays by at least `0.868` when the level grows by `1.105`. -/
theorem mx_decay {x y : ℝ} (hx : (mxGateLevel : ℝ) ≤ x) (hy : 1.105 * x ≤ y) :
    mxProfile .b y ≤ 0.868 * mxProfile .b x := by
  have hlx := le_log_of_two_pow_eighty_le hx
  have hx80 : (2 : ℝ) ^ 80 ≤ x := by rw [mxGateLevel_def] at hx; exact_mod_cast hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx80
  have hcx : (mxGateLevel : ℝ) ≤ 1.105 * x := le_trans hx (by linarith)
  refine le_trans (mxProfile_antitoneOn .b hcx hy) ?_
  rw [mxProfile_b, mxProfile_b, amix_b, Real.mul_rpow (by norm_num) hx0.le,
    Real.mul_rpow (by norm_num) hx0.le, Real.log_mul (by norm_num) hx0.ne']
  have hca := c_rpow_le
  have hc2 : (1.105 : ℝ) ^ (-2 : ℝ) ≤ 0.82 := by
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hlc : Real.log 1.105 ≤ 0.105 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.105 by norm_num); linarith
  have hlc0 : 0 ≤ Real.log 1.105 := Real.log_nonneg (by norm_num)
  obtain ⟨hu0, -⟩ := bootU_mem_Ioo
  obtain ⟨hv0, -⟩ := bootV_mem_Ioo
  have hB0 := fourierPrefactor_pos .b
  have hw0 : (0 : ℝ) ≤ (bootW : ℝ) := by rw [bootW_val]; norm_num
  set a : ℝ := (((29 / 20 : ℚ) : ℝ))
  set u := bootU .b
  set v := bootV .b
  set L := Real.log x
  set lc := Real.log 1.105
  set xa := x ^ (-a)
  set x2 := x ^ (-2 : ℝ)
  have hxa : 0 ≤ xa := Real.rpow_nonneg hx0.le _
  have hx2 : 0 ≤ x2 := Real.rpow_nonneg hx0.le _
  have hca0 : 0 ≤ (1.105 : ℝ) ^ (-a) := Real.rpow_nonneg (by norm_num) _
  have hc20 : 0 ≤ (1.105 : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  set K := 18 * fourierPrefactor .b * xa
  have hK : 0 ≤ K := by positivity
  set P := u * L + v
  have hP : 0 ≤ P := by positivity
  have hQ : u * (lc + L) + v ≤ 1.002 * P := by
    have h1 : u * lc ≤ u * 0.105 := mul_le_mul_of_nonneg_left hlc hu0.le
    have h2 : u * (160 / 3) ≤ u * L := mul_le_mul_of_nonneg_left hlx hu0.le
    nlinarith
  have hQ0 : 0 ≤ u * (lc + L) + v := by positivity
  have e1 : 18 * fourierPrefactor .b * ((1.105 : ℝ) ^ (-a) * xa) * (u * (lc + L) + v) =
      K * ((1.105 : ℝ) ^ (-a) * (u * (lc + L) + v)) := by ring
  have t1 : (1.105 : ℝ) ^ (-a) * (u * (lc + L) + v) ≤ 0.8655 * (1.002 * P) :=
    mul_le_mul hca hQ hQ0 (by norm_num)
  have t1' := mul_le_mul_of_nonneg_left t1 hK
  have t2 : (bootW : ℝ) * ((1.105 : ℝ) ^ (-2 : ℝ) * x2) ≤ (bootW : ℝ) * (0.82 * x2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hx2) hw0
  have hKP : 0 ≤ K * P := mul_nonneg hK hP
  have hwx : 0 ≤ (bootW : ℝ) * x2 := mul_nonneg hw0 hx2
  rw [e1]
  have e2 : 18 * fourierPrefactor .b * xa * P = K * P := rfl
  rw [e2]
  nlinarith

/-- `g_{j+1} ≤ 1.056² g_j` (via `log (B_{j+1}/B_j) ≤ 0.1101`). -/
theorem gOf_succ_le {S0 r0 : ℕ} (hR : RowRange S0 r0) (J : ℕ) (hJ : 1 ≤ J) :
    gOf S0 (J + 1) ≤ 1.115136 * gOf S0 J := by
  have h0 := log_ratio_nonneg hR J hJ
  have hBn : (100 * rowBlocks S0 (J + 1) : ℝ) ≤ 111 * rowBlocks S0 J + 99 := by
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have : 100 * rowBlocks S0 (i + 2) ≤ 111 * rowBlocks S0 (i + 1) + 99 := by
      show 100 * ((111 * rowBlocks S0 (i + 1) + 99) / 100) ≤ _; omega
    exact_mod_cast this
  have hBJ : (2 : ℝ) ^ 118 ≤ rowBlocks S0 J := by exact_mod_cast rowBlocks_ge hR J
  have hpos : (0 : ℝ) < rowBlocks S0 J := lt_of_lt_of_le (by positivity) hBJ
  have hB1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  have hle : (rowBlocks S0 J : ℝ) ≤ rowBlocks S0 (J + 1) := by
    exact_mod_cast rowBlocks_le_succ S0 J hJ
  have hpos' : (0 : ℝ) < rowBlocks S0 (J + 1) := lt_of_lt_of_le hpos hle
  have hsplit : Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 1) =
      Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J) +
        Real.log ((rowBlocks S0 J : ℝ) / rowBlocks S0 1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hl : Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J) ≤ 0.1101 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J by
      positivity)
    have h2 : (rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J ≤ 1.1101 := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  unfold gOf
  rw [hsplit]
  set κ := 53 + 2 * Real.log ((rowBlocks S0 J : ℝ) / rowBlocks S0 1)
  have hκ : 53 ≤ κ := by linarith
  have hb : (rowBlocks S0 (J + 1) : ℝ) ≤ 1.1101 * rowBlocks S0 J := by nlinarith
  have hl0 : 0 ≤ Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J) :=
    Real.log_nonneg (by rw [le_div_iff₀ hpos]; linarith)
  have e : (53 + 2 * (Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J) +
      Real.log ((rowBlocks S0 J : ℝ) / rowBlocks S0 1))) =
      κ + 2 * Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J) := by ring
  rw [e]
  have k1 : (κ + 2 * Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 J)) *
      rowBlocks S0 (J + 1) ≤ (κ + 0.2202) * (1.1101 * rowBlocks S0 J) :=
    mul_le_mul (by linarith) hb hpos'.le (by linarith)
  nlinarith

/-- (G2) from below: `k_{I+2} ≥ 1.105 k_{I+1}`. -/
theorem levels_ratio_ge {S0 r0 : ℕ} (hR : RowRange S0 r0) (I : ℕ) :
    1105 * rowLevels S0 r0 (I + 1) ≤ 1000 * rowLevels S0 r0 (I + 2) := by
  have hfl1 := dmax_add_le_floor hR I
  have hfl2 := dmax_add_le_floor hR (I + 1)
  have hk1 : rowLevels S0 r0 (I + 1) = ⌊((sumUpTo (rowBlocks S0) I : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 1) := rfl
  have hk2 : rowLevels S0 r0 (I + 2) = ⌊((sumUpTo (rowBlocks S0) (I + 1) : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 2) := rfl
  have hD2 : dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 2) =
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 1) +
        winHi (rowBlocks S0 (I + 2)) (rowRadii S0 r0 (I + 2)) := by
    simp only [dmaxOf, sum_range_succ (n := I + 2)]
  set F1 := ⌊((sumUpTo (rowBlocks S0) I : ℝ) - 40) / L3⌋₊ with hF1d
  set F2 := ⌊((sumUpTo (rowBlocks S0) (I + 1) : ℝ) - 40) / L3⌋₊ with hF2d
  set D1 := dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 1) with hD1
  set D2 := dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 2) with hD2d
  set Wn := winHi (rowBlocks S0 (I + 2)) (rowRadii S0 r0 (I + 2)) with hWn
  rw [hk1, hk2]
  suffices h : 1105 * ((F1 : ℝ) - D1) ≤ 1000 * ((F2 : ℝ) - D2) by
    have e1 : ((F1 - D1 : ℕ) : ℝ) = (F1 : ℝ) - D1 := Nat.cast_sub (by omega)
    have e2 : ((F2 - D2 : ℕ) : ℝ) = (F2 : ℝ) - D2 := Nat.cast_sub (by omega)
    have : ((1105 * (F1 - D1) : ℕ) : ℝ) ≤ ((1000 * (F2 - D2) : ℕ) : ℝ) := by
      push_cast [e1, e2]; linarith
    exact_mod_cast this
  have hS1 : sumUpTo (rowBlocks S0) (I + 1) = sumUpTo (rowBlocks S0) I + rowBlocks S0 (I + 1) := by
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
  have hd1 := sum_le_two_dmax (rowBlocks S0) (rowRadii S0 r0) (I + 1)
  rw [hS1] at hd1
  have hJ : (I + 1 + 1) * 2 ^ 118 ≤ sumUpTo (rowBlocks S0) (I + 1) := by
    have := Finset.card_nsmul_le_sum (range (I + 1 + 1)) (rowBlocks S0) (2 ^ 118)
      (fun j _ => rowBlocks_ge hR j)
    rwa [card_range, smul_eq_mul] at this
  rw [hS1] at hJ
  have hBn : 100 * rowBlocks S0 (I + 2) ≤ 111 * rowBlocks S0 (I + 1) + 99 := by
    show 100 * ((111 * rowBlocks S0 (I + 1) + 99) / 100) ≤ _; omega
  have hW2 : 2 * Wn ≤ rowBlocks S0 (I + 2) + 2 * rowRadii S0 r0 (I + 2) := by
    rw [hWn]; unfold winHi; omega
  have hr40 := rowRadii_le40 hR (I + 2) (by omega)
  have h11 := sum_le_next S0 (le_trans (by norm_num) hR.1) I
  have hS40 : 40 ≤ sumUpTo (rowBlocks S0) I :=
    le_trans (le_trans (by norm_num) hR.1) (S0_le_sum I)
  set s := sumUpTo (rowBlocks S0) I with hs
  set b := rowBlocks S0 (I + 1) with hb
  set b' := rowBlocks S0 (I + 2) with hb'
  set r' := rowRadii S0 r0 (I + 2) with hr'
  have hL := L3_lt'
  have hL' := L3_gt
  have hL3 : 0 < L3 := by linarith
  have hs40 : (40 : ℝ) ≤ s := by exact_mod_cast hS40
  have hb0 : (2 : ℝ) ^ 118 ≤ b := by exact_mod_cast rowBlocks_ge hR (I + 1)
  set X := ((s : ℝ) - 40) / L3 with hX
  set Y := (b : ℝ) / L3 with hY
  have hF1 : (F1 : ℝ) ≤ X := Nat.floor_le (div_nonneg (by linarith) hL3.le)
  have hF2 : X + Y < F2 + 1 := by
    rw [hF2d, hS1]
    have e : (((s + b : ℕ) : ℝ) - 40) / L3 = X + Y := by rw [hX, hY]; push_cast; ring
    rw [e]; exact Nat.lt_floor_add_one _
  have hX' : X ≤ 0.63132 * ((s : ℝ) - 40) := by
    rw [hX, div_le_iff₀ hL3]; nlinarith
  have hY' : 0.6309297 * (b : ℝ) ≤ Y := by
    rw [hY, le_div_iff₀ hL3]; nlinarith
  have hd1' : ((s : ℝ) + b) ≤ 2 * D1 + (I + 1 + 1) := by exact_mod_cast hd1
  have hJ' : ((I + 1 + 1) * 2 ^ 118 : ℝ) ≤ s + b := by exact_mod_cast hJ
  have hBn' : (100 * b' : ℝ) ≤ 111 * b + 99 := by exact_mod_cast hBn
  have hW2' : (2 * Wn : ℝ) ≤ b' + 2 * r' := by exact_mod_cast hW2
  have hr40' : (2 ^ 40 * r' : ℝ) ≤ b' := by exact_mod_cast hr40
  have h11' : (11 * s : ℝ) ≤ 100 * b := by exact_mod_cast h11
  have hD2' : (D2 : ℝ) = D1 + Wn := by exact_mod_cast hD2
  rw [hD2']
  linarith

/-- The dominating sequence of the tail. -/
noncomputable def Dt (S0 r0 j : ℕ) : ℝ :=
  (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * r0 + 1 + 44 * √(gOf S0 j)) *
    (mxProfile .b (rowLevels S0 r0 j) + mxProfile .b (rowLevels S0 r0 (j + 1)) +
      2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (j + 1) : ℝ) ^ 2 / 2.718281828 ^ 53))

section TailRange

variable {S0 r0 : ℕ} (hR : RowRange S0 r0)
include hR

theorem mx_level_nonneg (j : ℕ) : 0 ≤ mxProfile .b (rowLevels S0 r0 j) := by
  have hg := mkRow_gate hR j
  have hgate1 : (1 : ℝ) ≤ mxGateLevel := by rw [mxGateLevel_def]; norm_num
  exact mxProfile_nonneg .b (le_trans hgate1 (by exact_mod_cast hg))

theorem Dt_nonneg (j : ℕ) : 0 ≤ Dt S0 r0 j := by
  have h1 := mx_level_nonneg hR j
  have h2 := mx_level_nonneg hR (j + 1)
  unfold Dt
  positivity

theorem mx_level_succ_le (j : ℕ) (hj : 1 ≤ j) :
    mxProfile .b (rowLevels S0 r0 (j + 1)) ≤ 0.868 * mxProfile .b (rowLevels S0 r0 j) := by
  obtain ⟨I, rfl⟩ : ∃ I, j = I + 1 := ⟨j - 1, by omega⟩
  have hr := levels_ratio_ge hR I
  have hg := mkRow_gate hR (I + 1)
  apply mx_decay (by exact_mod_cast hg)
  have : (1105 * rowLevels S0 r0 (I + 1) : ℝ) ≤ 1000 * rowLevels S0 r0 (I + 2) := by
    exact_mod_cast hr
  linarith

theorem Dt_succ_le (j : ℕ) (hj : 1 ≤ j) : Dt S0 r0 (j + 1) ≤ 0.92 * Dt S0 r0 j := by
  have hg0 : 0 ≤ gOf S0 j := le_trans (by norm_num) (gOf_ge hR j hj)
  have hgs := gOf_succ_le hR j hj
  have hU : √(gOf S0 (j + 1)) ≤ 1.056 * √(gOf S0 j) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hg0]; linarith
  have hM1 := mx_level_succ_le hR j hj
  have hM2 := mx_level_succ_le hR (j + 1) (by omega)
  have hm0 := mx_level_nonneg hR j
  have hm1 := mx_level_nonneg hR (j + 1)
  have hm2 := mx_level_nonneg hR (j + 2)
  have hBn : (111 * rowBlocks S0 (j + 1) : ℝ) ≤ 100 * rowBlocks S0 (j + 2) := by
    have : 111 * rowBlocks S0 (j + 1) ≤ 100 * rowBlocks S0 (j + 2) := by
      show _ ≤ 100 * ((111 * rowBlocks S0 (j + 1) + 99) / 100); omega
    exact_mod_cast this
  have hBg : (2 : ℝ) ^ 118 ≤ rowBlocks S0 (j + 1) := by exact_mod_cast rowBlocks_ge hR (j + 1)
  have hB' : (0 : ℝ) < rowBlocks S0 (j + 1) := lt_of_lt_of_le (by positivity) hBg
  have hB'' : (0 : ℝ) < rowBlocks S0 (j + 2) := by linarith
  set B1 := (rowBlocks S0 1 : ℝ)
  set b := (rowBlocks S0 (j + 1) : ℝ)
  set b' := (rowBlocks S0 (j + 2) : ℝ)
  have hh : B1 ^ 2 / b' ^ 2 ≤ 0.868 * (B1 ^ 2 / b ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hb2 : 1.2321 * b ^ 2 ≤ b' ^ 2 := by nlinarith
    have hq : 0 ≤ B1 ^ 2 / b ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hb2 hq
    have e : B1 ^ 2 / b ^ 2 * b ^ 2 = B1 ^ 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hh' : B1 ^ 2 / b' ^ 2 / 2.718281828 ^ 53 ≤ 0.868 * (B1 ^ 2 / b ^ 2 / 2.718281828 ^ 53) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hh (by positivity)
  have hh0 : 0 ≤ B1 ^ 2 / b ^ 2 / 2.718281828 ^ 53 := by positivity
  unfold Dt
  rw [show j + 1 + 1 = j + 2 by ring]
  set U := 2 * (r0 : ℝ) + 1 + 44 * √(gOf S0 j)
  set U' := 2 * (r0 : ℝ) + 1 + 44 * √(gOf S0 (j + 1))
  set X := mxProfile .b (rowLevels S0 r0 j) + mxProfile .b (rowLevels S0 r0 (j + 1)) +
    2 * (B1 ^ 2 / b ^ 2 / 2.718281828 ^ 53)
  set X' := mxProfile .b (rowLevels S0 r0 (j + 1)) + mxProfile .b (rowLevels S0 r0 (j + 2)) +
    2 * (B1 ^ 2 / b' ^ 2 / 2.718281828 ^ 53)
  have hUU : U' ≤ 1.056 * U := by
    have : (0 : ℝ) ≤ r0 := Nat.cast_nonneg _
    have : 0 ≤ √(gOf S0 j) := Real.sqrt_nonneg _
    simp only [U, U']; linarith
  have hXX : X' ≤ 0.868 * X := by simp only [X, X']; linarith
  have hU0 : 0 ≤ U' := by positivity
  have hX0 : 0 ≤ X' := by positivity
  have hF : (0 : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  have k1 : U' * X' ≤ (1.056 * U) * (0.868 * X) := mul_le_mul hUU hXX hX0 (by positivity)
  have hUX : 0 ≤ U * X := by positivity
  have k2 : U' * X' ≤ 0.92 * (U * X) := by nlinarith
  have := mul_le_mul_of_nonneg_left k2 hF
  calc (3 / 4 + 2 ^ (-39 : ℤ)) * U' * X' = (3 / 4 + 2 ^ (-39 : ℤ)) * (U' * X') := by ring
    _ ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * (0.92 * (U * X)) := this
    _ = 0.92 * ((3 / 4 + 2 ^ (-39 : ℤ)) * U * X) := by ring

theorem E_le_Dt (j : ℕ) (hj : 1 ≤ j) : (mkRow S0 r0).E j ≤ Dt S0 r0 j := by
  have hW : ((mkRow S0 r0).W j : ℝ) ≤ 2 * r0 + 1 + 44 * √(gOf S0 j) := by
    have h1 : ((mkRow S0 r0).W j : ℝ) ≤ 2 * (radSum (rowRadii S0 r0) j : ℝ) + 1 := by
      exact_mod_cast W_le_two_radSum S0 r0 j
    have h2 := radSum_le_sqrt hR j hj
    linarith
  have hH := hoeffTerm_le (r0 := r0) (rowBlocks_one_ge hR) (j + 1) (by omega)
  have hm0 := mx_level_nonneg hR j
  have hm1 := mx_level_nonneg hR (j + 1)
  simp only [Sched.E]
  change (3 / 4 + 2 ^ (-39 : ℤ)) * ((mkRow S0 r0).W j : ℝ) *
    (mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1))) ≤ _
  unfold Dt
  have hF : (0 : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  have hX0 : 0 ≤ mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1)) := by positivity
  have hX : mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1)) ≤
      mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (j + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) := by
    linarith
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hW hX hX0 (by positivity)) hF

theorem Dt_sum_aux (G : ℕ) (hG : 1 ≤ G) : ∀ n,
    ∑ i ∈ range n, Dt S0 r0 (G + i) + 12.5 * Dt S0 r0 (G + n) ≤ 12.5 * Dt S0 r0 G
  | 0 => by simp
  | n + 1 => by
    have ih := Dt_sum_aux G hG n
    have h := Dt_succ_le hR (G + n) (by omega)
    rw [sum_range_succ, show G + (n + 1) = G + n + 1 by ring]
    linarith

/-- The tail: `∑_{i<n} E_{G+i} ≤ 12.5 Dt G`. -/
theorem tail_sum_le (G : ℕ) (hG : 1 ≤ G) (n : ℕ) :
    ∑ i ∈ range n, (mkRow S0 r0).E (G + i) ≤ 12.5 * Dt S0 r0 G := by
  have h1 := Dt_sum_aux hR G hG n
  have h2 := Dt_nonneg hR (G + n)
  have h3 : ∑ i ∈ range n, (mkRow S0 r0).E (G + i) ≤ ∑ i ∈ range n, Dt S0 r0 (G + i) :=
    sum_le_sum fun i _ => E_le_Dt hR (G + i) (by omega)
  linarith

/-- `Dt G` from certified data at `G`. -/
theorem Dt_le_of (G m kL kL' D D' nb nb' : ℕ) (hG : 1 ≤ G)
    (hm : (5300 + 21 * G) * rowBlocks S0 G < 200 * m ^ 2)
    (hk : kL ≤ rowLevels S0 r0 G) (hk' : kL' ≤ rowLevels S0 r0 (G + 1))
    (hg : mxGateLevel ≤ kL) (hg' : mxGateLevel ≤ kL')
    (hD : 0 < D) (hD' : 0 < D') (hDk : D ^ 20 ≤ kL ^ 29) (hDk' : D' ^ 20 ≤ kL' ^ 29)
    (hnb : kL < 2 ^ nb) (hnb' : kL' < 2 ^ nb') :
    Dt S0 r0 G ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * r0 + 1 + 44 * m) *
      (mxU kL D nb + mxU kL' D' nb' +
        2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (G + 1) : ℝ) ^ 2 / 2.718281828 ^ 53)) := by
  have hk1 := kappa_le (rowBlocks_one_ge hR) G hG
  have hB0 : (0 : ℝ) ≤ rowBlocks S0 G := Nat.cast_nonneg _
  have hmR : ((5300 + 21 * G) * rowBlocks S0 G : ℝ) < 200 * m ^ 2 := by exact_mod_cast hm
  have hgm : gOf S0 G ≤ (m : ℝ) ^ 2 := by
    unfold gOf
    have := mul_le_mul_of_nonneg_right hk1 hB0
    nlinarith
  have hsq : √(gOf S0 G) ≤ m := by
    rw [Real.sqrt_le_iff]; exact ⟨Nat.cast_nonneg _, hgm⟩
  have hM := mx_le_of hg hk hD hDk hnb
  have hM' := mx_le_of hg' hk' hD' hDk' hnb'
  have hm0 := mx_level_nonneg hR G
  have hm1 := mx_level_nonneg hR (G + 1)
  unfold Dt
  have hF : (0 : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  have hX0 : 0 ≤ mxProfile .b (rowLevels S0 r0 G : ℝ) + mxProfile .b (rowLevels S0 r0 (G + 1) : ℝ) +
      2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (G + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) := by
    positivity
  have hX : mxProfile .b (rowLevels S0 r0 G : ℝ) + mxProfile .b (rowLevels S0 r0 (G + 1) : ℝ) +
      2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (G + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) ≤
      mxU kL D nb + mxU kL' D' nb' +
        2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (G + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) := by
    unfold mxU; linarith
  have hU : 2 * (r0 : ℝ) + 1 + 44 * √(gOf S0 G) ≤ 2 * r0 + 1 + 44 * m := by linarith
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hU hX hX0 (by positivity)) hF

end TailRange

end CollatzPosDens.Level.FixedTime
