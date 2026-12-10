module

public import Level.FixedTime.Tail

/-!
# Fixed binary time: the kernel-checked budget certificate

A computable checker `certCheck S0 r0 ms Ds G` over `ℕ` (certificate lists: radii `m_j` with
`(5300 + 21 j) B_j < 200 m_j²`, roots `D_j` with `D_j^20 ≤ kL_j^29`) recomputes the blocks,
upper bounds `RU_j ≥ R_j`, `DU_j ≥ dmax_j`, lower bounds `kL_j ≤ k_j`, and fixed-point upper
bounds `N_j / 2^167 ≥ E_j` (`j < G`) and `Nt / 2^167 ≥ Dt G`, and checks
`(∑_{j<G} N_j + 12.5 Nt) / 2^167 ≤ 0.8763 - 2^-10 - 2^-98`. `sumE_of_cert` is its soundness;
the rows evaluate it with `decide +kernel` (GMP-backed kernel arithmetic, no extra axioms).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- `S_j`, computably. -/
def cS (S0 : ℕ) : ℕ → ℕ
  | 0 => S0
  | j + 1 => cS S0 j + rowBlocks S0 (j + 1)

/-- Radius upper bounds. -/
def cRad (r0 : ℕ) (ms : List ℕ) : ℕ → ℕ
  | 0 => r0
  | j + 1 => ms.getD (j + 1) 0 + 1

/-- Radius-sum upper bounds. -/
def cRU (r0 : ℕ) (ms : List ℕ) : ℕ → ℕ
  | 0 => r0
  | j + 1 => cRU r0 ms j + cRad r0 ms (j + 1)

/-- `dmax` upper bounds. -/
def cDU (S0 r0 : ℕ) (ms : List ℕ) : ℕ → ℕ
  | 0 => winHi S0 r0
  | j + 1 => cDU S0 r0 ms j + winHi (rowBlocks S0 (j + 1)) (cRad r0 ms (j + 1))

/-- Level lower bounds. -/
def ckL (S0 r0 : ℕ) (ms : List ℕ) : ℕ → ℕ
  | 0 => 45 * S0 / 1000
  | J + 1 => (cS S0 J - 40) * 6309297 / 10000000 - cDU S0 r0 ms (J + 1)

/-- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `10^21 · 18 · 1.0868 · (8.5794562 · 0.6931471808 nb + 6.24902664)`. -/
def cNum1 (nb : ℕ) : ℕ := 18 * 10868 * (85794562 * 6931471808 * nb + 624902664 * 10 ^ 9)

/-- `2^128 · mxU kL D (log₂ kL + 1)`, rounded up. -/
def cMx (kL D : ℕ) : ℕ :=
  cdiv (2 ^ 88 * cNum1 (Nat.log2 kL + 1) * 2 ^ 128) (10 ^ 21 * D) +
    cdiv (15000000 * 2 ^ 128) (164241 * kL ^ 2)

/-- `2^128 · 2 (B_1/B)²/2.718281828^53`, rounded up. -/
def cH (B1 B : ℕ) : ℕ := cdiv (2 * B1 ^ 2 * 10 ^ 477 * 2 ^ 128) (B ^ 2 * 2718281828 ^ 53)

/-- `2^128 ·` (the bracket of `E_j`). -/
def cY (S0 r0 : ℕ) (ms Ds : List ℕ) (j : ℕ) : ℕ :=
  cMx (ckL S0 r0 ms j) (Ds.getD j 0) + cMx (ckL S0 r0 ms (j + 1)) (Ds.getD (j + 1) 0) +
    cH (rowBlocks S0 1) (rowBlocks S0 (j + 1))

/-- `2^167 ·` (the bound on `E_j`). -/
def cN (S0 r0 : ℕ) (ms Ds : List ℕ) (j : ℕ) : ℕ :=
  (3 * 2 ^ 37 + 1) * (2 * cRU r0 ms j + 1) * cY S0 r0 ms Ds j

/-- Partial sums of `cN`. -/
def cA (S0 r0 : ℕ) (ms Ds : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cA S0 r0 ms Ds j + cN S0 r0 ms Ds j

/-- `2^167 ·` (the bound on `Dt G`). -/
def cNt (S0 r0 : ℕ) (ms Ds : List ℕ) (G : ℕ) : ℕ :=
  (3 * 2 ^ 37 + 1) * (2 * r0 + 1 + 44 * ms.getD G 0) * cY S0 r0 ms Ds G

/-- The per-index certificate conditions. -/
def cOK (S0 r0 : ℕ) (ms Ds : List ℕ) (j : ℕ) : Bool :=
  (j == 0 || decide ((5300 + 21 * j) * rowBlocks S0 j < 200 * ms.getD j 0 ^ 2)) &&
    decide (2 ^ 80 ≤ ckL S0 r0 ms j) && decide (0 < Ds.getD j 0) &&
    decide (Ds.getD j 0 ^ 20 ≤ ckL S0 r0 ms j ^ 29)

/-- The conditions for all `j ≤ n`. -/
def cAll (S0 r0 : ℕ) (ms Ds : List ℕ) : ℕ → Bool
  | 0 => cOK S0 r0 ms Ds 0
  | n + 1 => cAll S0 r0 ms Ds n && cOK S0 r0 ms Ds (n + 1)

/-- The certificate check. -/
def certCheck (S0 r0 : ℕ) (ms Ds : List ℕ) (G : ℕ) : Bool :=
  cAll S0 r0 ms Ds (G + 1) && decide (1 ≤ G) &&
    decide (10000 * (2 * cA S0 r0 ms Ds G + 25 * cNt S0 r0 ms Ds G) + 20000 * 2 ^ 157 +
      20000 * 2 ^ 69 ≤ 17526 * 2 ^ 167)

/-! ## Soundness -/

theorem cS_eq (S0 : ℕ) : ∀ j, cS S0 j = sumUpTo (rowBlocks S0) j
  | 0 => by show S0 = ∑ j ∈ range 1, rowBlocks S0 j; rw [sum_range_one]; rfl
  | j + 1 => by
    show cS S0 j + rowBlocks S0 (j + 1) = _
    rw [cS_eq S0 j]; unfold sumUpTo; rw [sum_range_succ (n := j + 1)]

theorem cAll_spec {S0 r0 : ℕ} {ms Ds : List ℕ} :
    ∀ n, cAll S0 r0 ms Ds n = true → ∀ j ≤ n, cOK S0 r0 ms Ds j = true
  | 0, h, j, hj => by rw [show j = 0 by omega]; exact h
  | n + 1, h, j, hj => by
    simp only [cAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge j (n + 1) with h' | h'
    · exact cAll_spec n h.1 j (by omega)
    · rw [show j = n + 1 by omega]; exact h.2

theorem cOK_spec {S0 r0 : ℕ} {ms Ds : List ℕ} {j : ℕ} (h : cOK S0 r0 ms Ds j = true) :
    (1 ≤ j → (5300 + 21 * j) * rowBlocks S0 j < 200 * ms.getD j 0 ^ 2) ∧
      2 ^ 80 ≤ ckL S0 r0 ms j ∧ 0 < Ds.getD j 0 ∧ Ds.getD j 0 ^ 20 ≤ ckL S0 r0 ms j ^ 29 := by
  simp only [cOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun hj => ?_, h2, h3, h4⟩
  rcases h1 with h1 | h1
  · omega
  · exact h1

theorem winHi_mono {B r r' : ℕ} (h : r ≤ r') : winHi B r ≤ winHi B r' := by
  unfold winHi; omega

theorem cdiv_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.div_add_mod' (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

theorem div_le_cdiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (cdiv (a * 2 ^ 128) b : ℝ) / 2 ^ 128 := by
  have h := cdiv_mul_ge (a * 2 ^ 128) b hb
  have hR : ((a * 2 ^ 128 : ℕ) : ℝ) ≤ ((cdiv (a * 2 ^ 128) b * b : ℕ) : ℝ) := by exact_mod_cast h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_div_iff₀ hb' (by positivity)]
  linarith

theorem mxU_le_cMx (kL D : ℕ) (hk : 0 < kL) (hD : 0 < D) :
    mxU kL D (Nat.log2 kL + 1) ≤ (cMx kL D : ℝ) / 2 ^ 128 := by
  have e : mxU kL D (Nat.log2 kL + 1) =
      ((2 ^ 88 * cNum1 (Nat.log2 kL + 1) : ℕ) : ℝ) / ((10 ^ 21 * D : ℕ) : ℝ) +
        ((15000000 : ℕ) : ℝ) / ((164241 * kL ^ 2 : ℕ) : ℝ) := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hk' : (kL : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    unfold mxU cNum1
    push_cast
    field_simp
    ring
  rw [e]
  have h1 := div_le_cdiv (2 ^ 88 * cNum1 (Nat.log2 kL + 1)) (10 ^ 21 * D) (by positivity)
  have h2 := div_le_cdiv 15000000 (164241 * kL ^ 2) (by positivity)
  unfold cMx
  push_cast at h1 h2 ⊢
  rw [add_div]
  linarith

set_option exponentiation.threshold 512 in
theorem hterm_le_cH (B1 B : ℕ) (hB : 0 < B) :
    2 * ((B1 : ℝ) ^ 2 / (B : ℝ) ^ 2 / 2.718281828 ^ 53) ≤ (cH B1 B : ℝ) / 2 ^ 128 := by
  have e : 2 * ((B1 : ℝ) ^ 2 / (B : ℝ) ^ 2 / 2.718281828 ^ 53) =
      ((2 * B1 ^ 2 * 10 ^ 477 : ℕ) : ℝ) / ((B ^ 2 * 2718281828 ^ 53 : ℕ) : ℝ) := by
    have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    rw [show (2.718281828 : ℝ) = 2718281828 / 10 ^ 9 by norm_num, div_pow, ← pow_mul]
    push_cast
    field_simp
    ring
  rw [e]
  exact div_le_cdiv _ _ (by positivity)

theorem fac_eq : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) = (3 * 2 ^ 37 + 1) / 2 ^ 39 := by norm_num

section CertRange

variable {S0 r0 : ℕ} (hR : RowRange S0 r0)
include hR

theorem E_nonneg (j : ℕ) : 0 ≤ (mkRow S0 r0).E j := by
  have h1 := mx_level_nonneg hR j
  have h2 := mx_level_nonneg hR (j + 1)
  simp only [Sched.E]
  change 0 ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * ((mkRow S0 r0).W j : ℝ) *
    (mxProfile .b (rowLevels S0 r0 j : ℝ) + mxProfile .b (rowLevels S0 r0 (j + 1) : ℝ) +
      2 * Real.exp (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1)))
  have := Real.exp_nonneg (-2 * (rowRadii S0 r0 (j + 1) : ℝ) ^ 2 / rowBlocks S0 (j + 1))
  apply mul_nonneg (by positivity)
  linarith

variable {ms Ds : List ℕ} {n : ℕ} (hA : ∀ j ≤ n, cOK S0 r0 ms Ds j = true)
include hA

theorem rad_le_cRad : ∀ j ≤ n, rowRadii S0 r0 j ≤ cRad r0 ms j
  | 0, _ => le_rfl
  | j + 1, hj => by
    have h := (cOK_spec (hA (j + 1) hj)).1 (by omega)
    exact rowRadii_le_of (rowBlocks_one_ge hR) (j + 1) _ (by omega) h

theorem radSum_le_cRU : ∀ j ≤ n, radSum (rowRadii S0 r0) j ≤ cRU r0 ms j
  | 0, _ => by simp [radSum, cRU]; rfl
  | j + 1, hj => by
    have ih := radSum_le_cRU j (by omega)
    have h := rad_le_cRad hR hA (j + 1) hj
    rw [radSum, sum_range_succ, ← radSum, cRU]
    omega

theorem dmax_le_cDU : ∀ j ≤ n, dmaxOf (rowBlocks S0) (rowRadii S0 r0) j ≤ cDU S0 r0 ms j
  | 0, _ => by simp [dmaxOf, cDU]; rfl
  | j + 1, hj => by
    have ih := dmax_le_cDU j (by omega)
    have h := winHi_mono (B := rowBlocks S0 (j + 1)) (rad_le_cRad hR hA (j + 1) hj)
    rw [dmaxOf, sum_range_succ, ← dmaxOf, cDU]
    omega

theorem ckL_le : ∀ j ≤ n, ckL S0 r0 ms j ≤ rowLevels S0 r0 j
  | 0, _ => le_rfl
  | J + 1, hj => by
    have h40 : 40 ≤ sumUpTo (rowBlocks S0) J :=
      le_trans (le_trans (by norm_num) hR.1) (S0_le_sum J)
    have h := rowLevels_ge_of (r0 := r0) J (cDU S0 r0 ms (J + 1)) h40 (dmax_le_cDU hR hA (J + 1) hj)
    rw [ckL, cS_eq]
    exact h

theorem E_le_cN (j : ℕ) (hj : j + 1 ≤ n) :
    (mkRow S0 r0).E j ≤ (cN S0 r0 ms Ds j : ℝ) / 2 ^ 167 := by
  obtain ⟨-, g1, d1, r1⟩ := cOK_spec (hA j (by omega))
  obtain ⟨-, g2, d2, r2⟩ := cOK_spec (hA (j + 1) hj)
  have hg : mxGateLevel ≤ ckL S0 r0 ms j := by rw [mxGateLevel_def]; exact g1
  have hg' : mxGateLevel ≤ ckL S0 r0 ms (j + 1) := by rw [mxGateLevel_def]; exact g2
  have h := E_le_of hR j (cRU r0 ms j) (ckL S0 r0 ms j) (ckL S0 r0 ms (j + 1))
    (Ds.getD j 0) (Ds.getD (j + 1) 0) (Nat.log2 (ckL S0 r0 ms j) + 1)
    (Nat.log2 (ckL S0 r0 ms (j + 1)) + 1) (radSum_le_cRU hR hA j (by omega))
    (ckL_le hR hA j (by omega)) (ckL_le hR hA (j + 1) hj) hg hg' d1 d2 r1 r2
    Nat.lt_log2_self Nat.lt_log2_self
  have hk1 : 0 < ckL S0 r0 ms j := lt_of_lt_of_le (by positivity) g1
  have hk2 : 0 < ckL S0 r0 ms (j + 1) := lt_of_lt_of_le (by positivity) g2
  have m1 := mxU_le_cMx _ _ hk1 d1
  have m2 := mxU_le_cMx _ _ hk2 d2
  have m3 := hterm_le_cH (rowBlocks S0 1) (rowBlocks S0 (j + 1))
    (lt_of_lt_of_le (by positivity) (rowBlocks_ge hR (j + 1)))
  refine le_trans h ?_
  rw [fac_eq]
  unfold cN cY
  push_cast
  have hX : mxU (ckL S0 r0 ms j) (Ds.getD j 0) (Nat.log2 (ckL S0 r0 ms j) + 1) +
      mxU (ckL S0 r0 ms (j + 1)) (Ds.getD (j + 1) 0) (Nat.log2 (ckL S0 r0 ms (j + 1)) + 1) +
      2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (j + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) ≤
      ((cMx (ckL S0 r0 ms j) (Ds.getD j 0) : ℝ) + cMx (ckL S0 r0 ms (j + 1)) (Ds.getD (j + 1) 0) +
        cH (rowBlocks S0 1) (rowBlocks S0 (j + 1))) / 2 ^ 128 := by
    rw [add_div, add_div]; linarith
  have hU : (0 : ℝ) ≤ (3 * 2 ^ 37 + 1) / 2 ^ 39 * (2 * (cRU r0 ms j : ℝ) + 1) := by positivity
  calc (3 * 2 ^ 37 + 1) / 2 ^ 39 * (2 * (cRU r0 ms j : ℝ) + 1) *
        (mxU (ckL S0 r0 ms j) (Ds.getD j 0) (Nat.log2 (ckL S0 r0 ms j) + 1) +
          mxU (ckL S0 r0 ms (j + 1)) (Ds.getD (j + 1) 0) (Nat.log2 (ckL S0 r0 ms (j + 1)) + 1) +
          2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (j + 1) : ℝ) ^ 2 / 2.718281828 ^ 53))
      ≤ (3 * 2 ^ 37 + 1) / 2 ^ 39 * (2 * (cRU r0 ms j : ℝ) + 1) *
        (((cMx (ckL S0 r0 ms j) (Ds.getD j 0) : ℝ) + cMx (ckL S0 r0 ms (j + 1)) (Ds.getD (j + 1) 0) +
          cH (rowBlocks S0 1) (rowBlocks S0 (j + 1))) / 2 ^ 128) := mul_le_mul_of_nonneg_left hX hU
    _ = _ := by ring

theorem sum_le_cA : ∀ m, m + 1 ≤ n →
    ∑ j ∈ range m, (mkRow S0 r0).E j ≤ (cA S0 r0 ms Ds m : ℝ) / 2 ^ 167
  | 0, _ => by simp [cA]
  | m + 1, hm => by
    have ih := sum_le_cA m (by omega)
    have h := E_le_cN hR hA m (by omega)
    rw [sum_range_succ, cA]
    push_cast
    rw [add_div]
    linarith

theorem Dt_le_cNt (G : ℕ) (hG : 1 ≤ G) (hGn : G + 1 ≤ n) :
    Dt S0 r0 G ≤ (cNt S0 r0 ms Ds G : ℝ) / 2 ^ 167 := by
  obtain ⟨hm, g1, d1, r1⟩ := cOK_spec (hA G (by omega))
  obtain ⟨-, g2, d2, r2⟩ := cOK_spec (hA (G + 1) hGn)
  have hg : mxGateLevel ≤ ckL S0 r0 ms G := by rw [mxGateLevel_def]; exact g1
  have hg' : mxGateLevel ≤ ckL S0 r0 ms (G + 1) := by rw [mxGateLevel_def]; exact g2
  have h := Dt_le_of hR G (ms.getD G 0) (ckL S0 r0 ms G) (ckL S0 r0 ms (G + 1))
    (Ds.getD G 0) (Ds.getD (G + 1) 0) (Nat.log2 (ckL S0 r0 ms G) + 1)
    (Nat.log2 (ckL S0 r0 ms (G + 1)) + 1) hG (hm hG)
    (ckL_le hR hA G (by omega)) (ckL_le hR hA (G + 1) hGn) hg hg' d1 d2 r1 r2
    Nat.lt_log2_self Nat.lt_log2_self
  have hk1 : 0 < ckL S0 r0 ms G := lt_of_lt_of_le (by positivity) g1
  have hk2 : 0 < ckL S0 r0 ms (G + 1) := lt_of_lt_of_le (by positivity) g2
  have m1 := mxU_le_cMx _ _ hk1 d1
  have m2 := mxU_le_cMx _ _ hk2 d2
  have m3 := hterm_le_cH (rowBlocks S0 1) (rowBlocks S0 (G + 1))
    (lt_of_lt_of_le (by positivity) (rowBlocks_ge hR (G + 1)))
  refine le_trans h ?_
  rw [fac_eq]
  unfold cNt cY
  push_cast
  have hX : mxU (ckL S0 r0 ms G) (Ds.getD G 0) (Nat.log2 (ckL S0 r0 ms G) + 1) +
      mxU (ckL S0 r0 ms (G + 1)) (Ds.getD (G + 1) 0) (Nat.log2 (ckL S0 r0 ms (G + 1)) + 1) +
      2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (G + 1) : ℝ) ^ 2 / 2.718281828 ^ 53) ≤
      ((cMx (ckL S0 r0 ms G) (Ds.getD G 0) : ℝ) + cMx (ckL S0 r0 ms (G + 1)) (Ds.getD (G + 1) 0) +
        cH (rowBlocks S0 1) (rowBlocks S0 (G + 1))) / 2 ^ 128 := by
    rw [add_div, add_div]; linarith
  have hU : (0 : ℝ) ≤ (3 * 2 ^ 37 + 1) / 2 ^ 39 * (2 * (r0 : ℝ) + 1 + 44 * (ms.getD G 0 : ℝ)) := by
    positivity
  calc (3 * 2 ^ 37 + 1) / 2 ^ 39 * (2 * (r0 : ℝ) + 1 + 44 * (ms.getD G 0 : ℝ)) *
        (mxU (ckL S0 r0 ms G) (Ds.getD G 0) (Nat.log2 (ckL S0 r0 ms G) + 1) +
          mxU (ckL S0 r0 ms (G + 1)) (Ds.getD (G + 1) 0) (Nat.log2 (ckL S0 r0 ms (G + 1)) + 1) +
          2 * ((rowBlocks S0 1 : ℝ) ^ 2 / (rowBlocks S0 (G + 1) : ℝ) ^ 2 / 2.718281828 ^ 53))
      ≤ (3 * 2 ^ 37 + 1) / 2 ^ 39 * (2 * (r0 : ℝ) + 1 + 44 * (ms.getD G 0 : ℝ)) *
        (((cMx (ckL S0 r0 ms G) (Ds.getD G 0) : ℝ) + cMx (ckL S0 r0 ms (G + 1)) (Ds.getD (G + 1) 0) +
          cH (rowBlocks S0 1) (rowBlocks S0 (G + 1))) / 2 ^ 128) := mul_le_mul_of_nonneg_left hX hU
    _ = _ := by ring

end CertRange

/-- **Soundness of the certificate.** -/
theorem sumE_of_cert {S0 r0 : ℕ} (hR : RowRange S0 r0) (ms Ds : List ℕ) (G : ℕ)
    (hc : certCheck S0 r0 ms Ds G = true) :
    ∀ N, ∑ j ∈ range N, (mkRow S0 r0).E j ≤ 8763 / 10000 - 2 ^ (-10 : ℤ) - 2 ^ (-98 : ℤ) := by
  simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hall, hG⟩, hfin⟩ := hc
  have hA := cAll_spec (G + 1) hall
  have hsum := sum_le_cA hR hA G (le_refl _)
  have htail : ∀ m, ∑ i ∈ range m, (mkRow S0 r0).E (G + i) ≤
      12.5 * ((cNt S0 r0 ms Ds G : ℝ) / 2 ^ 167) := fun m =>
    (tail_sum_le hR G hG m).trans (by
      have := Dt_le_cNt hR hA G hG le_rfl; linarith)
  have hfinR : (10000 * (2 * (cA S0 r0 ms Ds G : ℝ) + 25 * cNt S0 r0 ms Ds G) + 20000 * 2 ^ 157 +
      20000 * 2 ^ 69 : ℝ) ≤ 17526 * 2 ^ 167 := by exact_mod_cast hfin
  have hbound : (cA S0 r0 ms Ds G : ℝ) / 2 ^ 167 + 12.5 * ((cNt S0 r0 ms Ds G : ℝ) / 2 ^ 167) ≤
      8763 / 10000 - 2 ^ (-10 : ℤ) - 2 ^ (-98 : ℤ) := by
    have e1 : (2 : ℝ) ^ (-10 : ℤ) * 2 ^ 167 = 2 ^ 157 := by norm_num
    have e2 : (2 : ℝ) ^ (-98 : ℤ) * 2 ^ 167 = 2 ^ 69 := by norm_num
    have e0 : (cA S0 r0 ms Ds G : ℝ) / 2 ^ 167 + 12.5 * ((cNt S0 r0 ms Ds G : ℝ) / 2 ^ 167) =
        ((cA S0 r0 ms Ds G : ℝ) + 12.5 * cNt S0 r0 ms Ds G) / 2 ^ 167 := by ring
    rw [e0, div_le_iff₀ (by positivity), sub_mul, sub_mul, e1, e2]
    linarith
  intro N
  rcases Nat.lt_or_ge N G with hN | hN
  · have hsub : ∑ j ∈ range N, (mkRow S0 r0).E j ≤ ∑ j ∈ range G, (mkRow S0 r0).E j :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hN.le) (fun j _ _ => E_nonneg hR j)
    have h0 : 0 ≤ (cNt S0 r0 ms Ds G : ℝ) / 2 ^ 167 := by positivity
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, N = G + m := ⟨N - G, by omega⟩
    rw [sum_range_add]
    have := htail m
    linarith

end CollatzPosDens.Level.FixedTime
