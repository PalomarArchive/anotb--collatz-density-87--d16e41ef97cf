module

public import Level.FixedTime.Main
public import CollatzPosDens.Mixing.MxProfileAntitone
public import CollatzPosDens.Recipe.PhBootUUpper
public import CollatzPosDens.Recipe.PhBootVUpper

/-!
# Fixed binary time: the two concrete schedules

`mkRow S0 r0` is the following schedule:
* `B 0 = S_0`, `B 1 = ⌊0.15 S_0⌋`, `B (j+1) = ⌈1.11 B j⌉`;
* `r 0 = r_0 = ⌈√(8 S_0)⌉` (an explicit literal), `r j = ⌊√⌊κ_j B_j / 2⌋⌋ + 2` with
  `κ_j = 53 + 2 ln(B_j / B_1)`;
* `k 0 = ⌊0.045 S_0⌋`, `k (J+1) = ⌊(S_J - 40)/log₂ 3⌋ - dmax_{J+1}`;
* `ℓmax_J = μ B_{J+1} + log₂3 (2R_J + 2R_{J+1}) + 4`, `m_J = ⌊log₂ W_J⌋ + 101`,
  `ζ_J = (μ + m_J + log₂3 √(m_J ln 2 · ℓmax_J/μ))/μ`, `dT_J = ⌈(ℓmax_J(1/μ - 1) + ζ_J)/log₂3⌉`.

Rows:
* row A: `S_0 = 2^123`, `r_0 = 2^63`, `q = 5795434061622233215083970819677078159` (`2^122.124`),
  certified `∑ E_j ≤ 0.8028476344` with the envelope `2^96 x^{-1.45} ln x ≥ 𝔐_b` → `K = 117`;
* row B: `S_0 = 11·2^119`, `r_0 = 7647616087025832027`,
  `q = 3984360917365285336676777750216164893` (`2^121.584`),
  certified `∑ E_j ≤ 0.7531501254` with the exact `𝔐_b` (Lean-proved constants) → `K = 116`.

Every field of `Good` except `budget` is stated once for the whole range `RowRange` (both rows
are in it); `budget` is row-specific.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- Block lengths. -/
def rowBlocks (S0 : ℕ) : ℕ → ℕ
  | 0 => S0
  | 1 => 150 * S0 / 1000
  | j + 2 => (111 * rowBlocks S0 (j + 1) + 99) / 100

/-- Radii. -/
noncomputable def rowRadii (S0 r0 : ℕ) : ℕ → ℕ
  | 0 => r0
  | j + 1 => Nat.sqrt ⌊(53 + 2 * Real.log ((rowBlocks S0 (j + 1) : ℝ) / rowBlocks S0 1)) *
      rowBlocks S0 (j + 1) / 2⌋₊ + 2

/-- Cumulative upper window end. -/
def dmaxOf (B r : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ range (J + 1), winHi (B j) (r j)

/-- Cumulative lower window end. -/
def dminOf (B r : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ range (J + 1), winLo (B j) (r j)

/-- `R_J = r_0 + ⋯ + r_J`. -/
def radSum (r : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ range (J + 1), r j

/-- Levels. -/
noncomputable def rowLevels (S0 r0 : ℕ) : ℕ → ℕ
  | 0 => 45 * S0 / 1000
  | J + 1 => ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1)

/-- `ℓmax_J`. -/
noncomputable def rowLmax (S0 r0 : ℕ) (J : ℕ) : ℝ :=
  mu * rowBlocks S0 (J + 1) +
    L3 * (2 * radSum (rowRadii S0 r0) J + 2 * radSum (rowRadii S0 r0) (J + 1)) + 4

/-- `W_J`. -/
noncomputable def rowW (S0 r0 : ℕ) (J : ℕ) : ℕ :=
  dmaxOf (rowBlocks S0) (rowRadii S0 r0) J - dminOf (rowBlocks S0) (rowRadii S0 r0) J + 1

/-- `m_J = ⌊log₂ W_J⌋ + 101 ≥ ⌈log₂ W_J⌉ + 100`. -/
noncomputable def rowMT (S0 r0 : ℕ) (J : ℕ) : ℕ := Nat.log 2 (rowW S0 r0 J) + 101

/-- `ζ_J`. -/
noncomputable def rowZeta (S0 r0 : ℕ) (J : ℕ) : ℝ :=
  (mu + rowMT S0 r0 J + L3 * √((rowMT S0 r0 J : ℝ) * Real.log 2 * (rowLmax S0 r0 J / mu))) / mu

/-- `dT_J`. -/
noncomputable def rowDT (S0 r0 : ℕ) (J : ℕ) : ℕ :=
  ⌈(rowLmax S0 r0 J * (1 / mu - 1) + rowZeta S0 r0 J) / L3⌉₊

/-- The schedule with initial length `S0` and radius `r0`. -/
noncomputable def mkRow (S0 r0 : ℕ) : Sched where
  B := rowBlocks S0
  r := rowRadii S0 r0
  k := rowLevels S0 r0
  lmax := rowLmax S0 r0
  zeta := rowZeta S0 r0
  mT := rowMT S0 r0
  dT := rowDT S0 r0

/-- The range of initial data in which the structural fields of `Good` are proved. -/
def RowRange (S0 r0 : ℕ) : Prop :=
  2 ^ 122 ≤ S0 ∧ S0 ≤ 2 ^ 124 ∧ 8 * S0 ≤ r0 ^ 2 ∧ r0 ≤ 2 ^ 64

/-! ## Elementary facts about the blocks -/

theorem rowBlocks_le_succ (S0 : ℕ) : ∀ j, 1 ≤ j → rowBlocks S0 j ≤ rowBlocks S0 (j + 1)
  | j + 1, _ => by
    show rowBlocks S0 (j + 1) ≤ (111 * rowBlocks S0 (j + 1) + 99) / 100
    omega

theorem rowBlocks_one_le (S0 : ℕ) : ∀ j, 1 ≤ j → rowBlocks S0 1 ≤ rowBlocks S0 j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rfl
    · exact (ih h).trans (rowBlocks_le_succ S0 j h)

/-- `log x ≤ x/16 + 2` for `x > 0`. -/
theorem log_le_div16_add_two {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 16 + 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 16 by positivity)
  have h2 : Real.log (x / 16) = Real.log x - 4 * Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  have h3 := Real.log_two_lt_d9
  linarith

/-- `log x ≤ x/2^20 + 13` for `x > 0`. -/
theorem log_le_div20_add {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 ^ 20 + 13 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 20 by positivity)
  have h2 : Real.log (x / 2 ^ 20) = Real.log x - 20 * Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num), Real.log_pow]
    push_cast; ring
  have h3 := Real.log_two_lt_d9
  linarith

theorem L3_lt : L3 < 1.585 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  rw [L3, Real.logb, div_lt_iff₀ (by linarith)]
  linarith

theorem two_mul_dmaxOf_le (B r : ℕ → ℕ) (J : ℕ) :
    2 * dmaxOf B r J ≤ sumUpTo B J + 2 * radSum r J := by
  induction J with
  | zero => simp only [dmaxOf, sumUpTo, radSum, zero_add, sum_range_one, winHi]; omega
  | succ J ih =>
    simp only [dmaxOf, sumUpTo, radSum, sum_range_succ (n := J + 1)] at ih ⊢
    have : 2 * winHi (B (J + 1)) (r (J + 1)) ≤ B (J + 1) + 2 * r (J + 1) := by
      unfold winHi; omega
    omega

theorem dmaxOf_le_dminOf_add (B r : ℕ → ℕ) (J : ℕ) :
    dmaxOf B r J ≤ dminOf B r J + 2 * radSum r J := by
  induction J with
  | zero => simp only [dmaxOf, dminOf, radSum, zero_add, sum_range_one, winHi, winLo]; omega
  | succ J ih =>
    simp only [dmaxOf, dminOf, radSum, sum_range_succ (n := J + 1)] at ih ⊢
    have : winHi (B (J + 1)) (r (J + 1)) ≤ winLo (B (J + 1)) (r (J + 1)) + 2 * r (J + 1) := by
      unfold winHi winLo; omega
    omega

/-- `3^F 2^40 ≤ 2^S` from `F log₂ 3 + 40 ≤ S`. -/
theorem three_pow_mul_le_of {F S : ℕ} (h : (F : ℝ) * L3 + 40 ≤ S) : 3 ^ F * 2 ^ 40 ≤ 2 ^ S := by
  have e3 : (3 : ℝ) ^ F = (2 : ℝ) ^ ((F : ℝ) * L3) := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      show (2 : ℝ) ^ L3 = 3 from Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  have : (3 : ℝ) ^ F * 2 ^ 40 ≤ 2 ^ S := by
    rw [e3, ← Real.rpow_natCast 2 40, ← Real.rpow_add two_pos, ← Real.rpow_natCast 2 S]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  exact_mod_cast this

/-- `3^F 2^c ≤ 2^S` from `F log₂ 3 + c ≤ S`. -/
theorem three_pow_mul_two_pow_le {F S c : ℕ} (h : (F : ℝ) * L3 + c ≤ S) :
    3 ^ F * 2 ^ c ≤ 2 ^ S := by
  have e3 : (3 : ℝ) ^ F = (2 : ℝ) ^ ((F : ℝ) * L3) := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      show (2 : ℝ) ^ L3 = 3 from Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  have : (3 : ℝ) ^ F * 2 ^ c ≤ 2 ^ S := by
    rw [e3, ← Real.rpow_natCast 2 c, ← Real.rpow_add two_pos, ← Real.rpow_natCast 2 S]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  exact_mod_cast this

theorem radSum_le_succ (r : ℕ → ℕ) (J : ℕ) : radSum r J ≤ radSum r (J + 1) := by
  simp only [radSum, sum_range_succ (n := J + 1)]; omega


theorem L3_gt : 1.584 < L3 := by
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  rw [L3, Real.logb, lt_div_iff₀ (by linarith [Real.log_two_gt_d9])]
  linarith

theorem mu_gt : 0.2075 < mu := by unfold mu; linarith [L3_lt]
theorem mu_lt : mu < 0.208 := by unfold mu; linarith [L3_gt]

/-- `log x ≤ x/2^90 + 62` for `x > 0`. -/
theorem log_le_div90_add {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 ^ 90 + 62 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 90 by positivity)
  have h2 : Real.log (x / 2 ^ 90) = Real.log x - 90 * Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num), Real.log_pow]
    push_cast; ring
  have h3 := Real.log_two_lt_d9
  linarith

theorem nat_aux_log (l : ℕ) : 2 ^ 50 * (l + 101) ≤ 2 ^ l + 2 ^ 60 := by
  rcases lt_or_ge l 60 with h | h
  · have : 2 ^ 50 * (l + 101) ≤ 2 ^ 50 * 161 := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ 50 * 161 ≤ 2 ^ 60 := by norm_num
    exact this.trans (h2.trans (Nat.le_add_left _ _))
  · have key : 2 ^ 50 * (l + 101) ≤ 2 ^ l := by
      induction l, h using Nat.le_induction with
      | base => norm_num
      | succ n _ ih => rw [pow_succ]; omega
    omega

/-- `11 S_J ≤ 100 B_{J+1}`. -/
theorem sum_le_next (S0 : ℕ) (h25 : 25 ≤ S0) (J : ℕ) :
    11 * sumUpTo (rowBlocks S0) J ≤ 100 * rowBlocks S0 (J + 1) := by
  have aux : ∀ J, 11 * sumUpTo (rowBlocks S0) J + 100 * rowBlocks S0 1 ≤
      100 * rowBlocks S0 (J + 1) + 11 * S0 := by
    intro J
    induction J with
    | zero =>
      show 11 * (∑ j ∈ range 1, rowBlocks S0 j) + 100 * rowBlocks S0 1 ≤
        100 * rowBlocks S0 1 + 11 * S0
      rw [sum_range_one]; show 11 * S0 + _ ≤ _; omega
    | succ J ih =>
      rw [sumUpTo, sum_range_succ, ← sumUpTo]
      show _ ≤ 100 * ((111 * rowBlocks S0 (J + 1) + 99) / 100) + _
      omega
  have h1 := aux J
  have : 11 * S0 ≤ 100 * rowBlocks S0 1 := by show 11 * S0 ≤ 100 * (150 * S0 / 1000); omega
  omega

/-- `g_j = κ_j B_j / 2`, the square of the radius `r_j` (up to rounding). -/
noncomputable def gOf (S0 j : ℕ) : ℝ :=
  (53 + 2 * Real.log ((rowBlocks S0 j : ℝ) / rowBlocks S0 1)) * rowBlocks S0 j / 2

/-- `log x ≤ x / 2.718` for `x > 0`. -/
theorem log_le_div_e {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2.718 := by
  have he := Real.exp_one_gt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx he0)
  rw [Real.log_div hx.ne' he0.ne', Real.log_exp] at h1
  have : x / Real.exp 1 ≤ x / 2.718 := div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith)
  linarith

/-- Scaling of the bootstrap profile: `𝔐_b(x) ≤ c² 𝔐_b(c x)` for `c ≥ 1`, `x ≥ 1`. -/
theorem mx_scale {x c : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ c) :
    mxProfile .b x ≤ c ^ 2 * mxProfile .b (c * x) := by
  rw [mxProfile_b, mxProfile_b]
  have hx0 : 0 ≤ x := by linarith
  have hc0 : 0 < c := by linarith
  have ha2 : (amix .b : ℝ) ≤ 2 := by exact_mod_cast (amix_lt_two .b).le
  obtain ⟨hu0, -⟩ := bootU_mem_Ioo
  obtain ⟨hv0, -⟩ := bootV_mem_Ioo
  have hB0 := fourierPrefactor_pos .b
  have hw0 : (0 : ℝ) ≤ bootW := by rw [bootW_val]; norm_num
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  rw [Real.mul_rpow hc0.le hx0, Real.mul_rpow hc0.le hx0, Real.log_mul hc0.ne' (by linarith)]
  set A := x ^ (-(amix .b : ℝ)) with hA
  set P := c ^ (-(amix .b : ℝ)) with hP
  set Q := c ^ (-2 : ℝ) with hQ
  set X2 := x ^ (-2 : ℝ) with hX2
  have hA0 : 0 ≤ A := Real.rpow_nonneg hx0 _
  have hX20 : 0 ≤ X2 := Real.rpow_nonneg hx0 _
  have hQP : Q ≤ P := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  have hcQ : c ^ 2 * Q = 1 := by
    rw [hQ, Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  have hcP : 1 ≤ c ^ 2 * P := by
    have := mul_le_mul_of_nonneg_left hQP (show 0 ≤ c ^ 2 by positivity)
    linarith
  set K := 18 * fourierPrefactor .b * A * (bootU .b * Real.log x + bootV .b) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : P * K ≤ 18 * fourierPrefactor .b * (P * A) *
      (bootU .b * (Real.log c + Real.log x) + bootV .b) := by
    rw [hK]
    have : 0 ≤ 18 * fourierPrefactor .b * (P * A) := by
      have : 0 ≤ P := le_trans (Real.rpow_nonneg hc0.le _) hQP
      positivity
    have h2 : bootU .b * Real.log x + bootV .b ≤ bootU .b * (Real.log c + Real.log x) + bootV .b := by
      nlinarith
    have := mul_le_mul_of_nonneg_left h2 this
    linarith
  have h3 : K ≤ c ^ 2 * P * K := le_mul_of_one_le_left hK0 hcP
  have h4 : bootW * X2 = c ^ 2 * (bootW * (Q * X2)) := by
    rw [show c ^ 2 * (bootW * (Q * X2)) = (c ^ 2 * Q) * (bootW * X2) by ring, hcQ, one_mul]
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c ^ 2 by positivity)
  nlinarith

/-- `𝔐_b(k) ≤ 2 𝔐_b(k')` when the gate `≤ k' ≤ 1.4 k`. -/
theorem mx_half {k k' : ℝ} (hk : (mxGateLevel : ℝ) ≤ k') (hkk : k' ≤ 1.4 * k) :
    mxProfile .b k ≤ 2 * mxProfile .b k' := by
  have hg : (2 : ℝ) ≤ mxGateLevel := by rw [mxGateLevel_def]; norm_num
  have hk1 : 1 ≤ k := by nlinarith
  have h1 := mx_scale hk1 (show (1 : ℝ) ≤ 1.4 by norm_num)
  have h2 := mxProfile_antitoneOn .b hk hkk
  have h0 : 0 ≤ mxProfile .b (1.4 * k) := mxProfile_nonneg .b (by nlinarith)
  nlinarith

theorem sum_le_two_dmax (B r : ℕ → ℕ) (J : ℕ) : sumUpTo B J ≤ 2 * dmaxOf B r J + (J + 1) := by
  induction J with
  | zero => simp only [dmaxOf, sumUpTo, zero_add, sum_range_one, winHi]; omega
  | succ J ih =>
    simp only [dmaxOf, sumUpTo, sum_range_succ (n := J + 1)] at ih ⊢
    have : B (J + 1) ≤ 2 * winHi (B (J + 1)) (r (J + 1)) + 1 := by unfold winHi; omega
    omega

theorem dminOf_le_dmaxOf (B r : ℕ → ℕ) (hr : ∀ j, 1 ≤ r j) (J : ℕ) : dminOf B r J ≤ dmaxOf B r J := by
  unfold dminOf dmaxOf
  exact sum_le_sum fun j _ => by have := hr j; unfold winLo winHi; omega

/-! ## The fields of `Good` on the range (structural and all-`J` growth bounds) -/

section Range

variable {S0 r0 : ℕ} (hR : RowRange S0 r0)
include hR

theorem rowBlocks_one_ge : 2 ^ 118 ≤ rowBlocks S0 1 := by
  show 2 ^ 118 ≤ 150 * S0 / 1000
  have h := hR.1
  rw [show (2 : ℕ) ^ 122 = 16 * 2 ^ 118 by norm_num] at h
  generalize (2 : ℕ) ^ 118 = Q at h ⊢
  omega

theorem rowBlocks_ge : ∀ j, 2 ^ 118 ≤ rowBlocks S0 j
  | 0 => by
    show 2 ^ 118 ≤ S0
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hR.1
  | j + 1 => (rowBlocks_one_ge hR).trans (rowBlocks_one_le S0 (j + 1) (by omega))

theorem two_r0_add_le : 2 * r0 + 17 ≤ S0 := by
  have h1 := hR.2.2.2
  have h2 : 2 ^ 65 + 17 ≤ S0 := le_trans (by norm_num) hR.1
  rw [show (2 : ℕ) ^ 65 = 2 * 2 ^ 64 by norm_num] at h2
  omega

/-- Radii are tiny: `2^9 r_j ≤ B_j` for `j ≥ 1`. -/
theorem rowRadii_le : ∀ j, 1 ≤ j → 2 ^ 9 * rowRadii S0 r0 j ≤ rowBlocks S0 j
  | j + 1, _ => by
    show 2 ^ 9 * (Nat.sqrt ⌊(53 + 2 * Real.log ((rowBlocks S0 (j + 1) : ℝ) / rowBlocks S0 1)) *
      rowBlocks S0 (j + 1) / 2⌋₊ + 2) ≤ rowBlocks S0 (j + 1)
    set B := rowBlocks S0 (j + 1) with hBdef
    set B1 := rowBlocks S0 1 with hB1def
    have hB : 2 ^ 118 ≤ B := rowBlocks_ge hR (j + 1)
    have hB1 : 2 ^ 118 ≤ B1 := rowBlocks_one_ge hR
    have hB16 : 2 ^ 20 ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hB
    set n := B / 2 ^ 9 - 2 with hn
    have hn1 : 1 ≤ n := by omega
    have hx : (2 : ℝ) ^ 118 ≤ B := by exact_mod_cast hB
    have hx1 : (1 : ℝ) ≤ B1 := by exact_mod_cast le_trans Nat.one_le_two_pow hB1
    have hx0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hx
    have hlog : Real.log ((B : ℝ) / B1) ≤ B / 2 ^ 20 + 13 := by
      refine le_trans (Real.log_le_log (by positivity) (div_le_self hx0.le hx1)) ?_
      exact log_le_div20_add hx0
    have hnR : ((B : ℝ) - 3 * 2 ^ 9) / 2 ^ 9 ≤ n := by
      have : B ≤ 2 ^ 9 * n + 3 * 2 ^ 9 := by omega
      have : (B : ℝ) ≤ 2 ^ 9 * n + 3 * 2 ^ 9 := by exact_mod_cast this
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hn2 : (((B : ℝ) - 3 * 2 ^ 9) / 2 ^ 9) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by apply div_nonneg _ (by norm_num); linarith) hnR 2
    have hlt : (53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2 < ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hBB : (2 : ℝ) ^ 118 * B ≤ B * B := mul_le_mul_of_nonneg_right hx hx0.le
      have : (53 + 2 * Real.log ((B : ℝ) / B1)) * B ≤ (79 + B / 2 ^ 19) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hx0.le
      nlinarith
    have hm : ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ < n ^ 2 :=
      (Nat.floor_lt' (by positivity)).2 hlt
    have hs : Nat.sqrt ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ < n :=
      Nat.sqrt_lt'.2 hm
    omega

/-- `4 B_{J+1} ≤ S_J`. -/
theorem four_rowBlocks_le : ∀ J, 4 * rowBlocks S0 (J + 1) ≤ sumUpTo (rowBlocks S0) J := by
  intro J
  induction J with
  | zero =>
    simp only [sumUpTo, sum_range_one]
    show 4 * (150 * S0 / 1000) ≤ S0
    omega
  | succ J ih =>
    have h8 : 8 ≤ rowBlocks S0 (J + 1) := le_trans (by norm_num) (rowBlocks_ge hR (J + 1))
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
    show 4 * ((111 * rowBlocks S0 (J + 1) + 99) / 100) ≤ _
    omega

/-- `2^9 R_J ≤ 2^9 r_0 + S_J`. -/
theorem radSum_le : ∀ J, 2 ^ 9 * radSum (rowRadii S0 r0) J ≤ 2 ^ 9 * r0 + sumUpTo (rowBlocks S0) J := by
  intro J
  induction J with
  | zero => simp only [radSum, sumUpTo, sum_range_one]; show 2 ^ 9 * r0 ≤ 2 ^ 9 * r0 + S0; omega
  | succ J ih =>
    rw [radSum, sum_range_succ, ← radSum, sumUpTo, sum_range_succ, ← sumUpTo]
    have := rowRadii_le hR (J + 1) (by omega)
    rw [mul_add]
    omega

/-- The level floor dominates: `dmax_{J+1} + 2^80 ≤ ⌊(S_J - 40)/log₂ 3⌋`. -/
theorem dmax_add_le_floor (J : ℕ) :
    dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) + 2 ^ 80 ≤
      ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ := by
  have h1 := two_mul_dmaxOf_le (rowBlocks S0) (rowRadii S0 r0) (J + 1)
  have h2 := radSum_le hR (J + 1)
  have h3 := four_rowBlocks_le hR J
  have hS1 : sumUpTo (rowBlocks S0) (J + 1) = sumUpTo (rowBlocks S0) J + rowBlocks S0 (J + 1) := by
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
  rw [hS1] at h1 h2
  have hr0 := hR.2.2.2
  have hS0 : S0 ≤ sumUpTo (rowBlocks S0) J := by
    rw [sumUpTo, sum_range_succ', show rowBlocks S0 0 = S0 from rfl]
    omega
  set S := sumUpTo (rowBlocks S0) J with hS
  have hSge : 2 ^ 122 ≤ S := hR.1.trans hS0
  set d := dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) with hd
  set R := radSum (rowRadii S0 r0) (J + 1) with hRdef
  set b := rowBlocks S0 (J + 1) with hb
  -- in ℕ: `2^11 d ≤ 1285 S + 2^75` (`d ≤ 0.6275 S + 2^64`)
  have hdN : 2 ^ 11 * d ≤ 1285 * S + 2 ^ 75 := by
    rw [show (2 : ℕ) ^ 75 = 2 ^ 11 * 2 ^ 64 by norm_num]
    rw [show (2 : ℕ) ^ 9 = 512 by norm_num] at h2
    rw [show (2 : ℕ) ^ 11 = 2048 by norm_num]
    generalize (2 : ℕ) ^ 64 = P at hr0 ⊢
    omega
  have hdR : (2 : ℝ) ^ 11 * d ≤ 1285 * S + 2 ^ 75 := by exact_mod_cast hdN
  have hSR : (2 : ℝ) ^ 122 ≤ S := by exact_mod_cast hSge
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hL3' := L3_lt
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hL3]
  push_cast
  have hd0 : (0 : ℝ) ≤ d + 2 ^ 80 := by positivity
  have := mul_le_mul_of_nonneg_left hL3'.le hd0
  linarith

theorem mkRow_B_pos : ∀ j, 1 ≤ (mkRow S0 r0).B j := fun j =>
  le_trans Nat.one_le_two_pow (rowBlocks_ge hR j)

theorem mkRow_rad : ∀ j, 2 * (mkRow S0 r0).r j ≤ (mkRow S0 r0).B j
  | 0 => by
    show 2 * r0 ≤ S0
    have := two_r0_add_le hR
    omega
  | j + 1 => by
    show 2 * (Nat.sqrt ⌊(53 + 2 * Real.log ((rowBlocks S0 (j + 1) : ℝ) / rowBlocks S0 1)) *
      rowBlocks S0 (j + 1) / 2⌋₊ + 2) ≤ rowBlocks S0 (j + 1)
    set B := rowBlocks S0 (j + 1) with hBdef
    set B1 := rowBlocks S0 1 with hB1def
    have hB : 2 ^ 118 ≤ B := rowBlocks_ge hR (j + 1)
    have hB1 : 2 ^ 118 ≤ B1 := rowBlocks_one_ge hR
    have hB16 : 16 ≤ B := le_trans (by norm_num) hB
    set n := B / 2 - 2 with hn
    have hn1 : 1 ≤ n := by omega
    have hx : (2 : ℝ) ^ 118 ≤ B := by exact_mod_cast hB
    have hx1 : (1 : ℝ) ≤ B1 := by exact_mod_cast le_trans Nat.one_le_two_pow hB1
    have hx0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hx
    have hlog : Real.log ((B : ℝ) / B1) ≤ B / 16 + 2 := by
      refine le_trans (Real.log_le_log (by positivity) (div_le_self hx0.le hx1)) ?_
      exact log_le_div16_add_two hx0
    have hnR : ((B : ℝ) - 5) / 2 ≤ n := by
      have : B ≤ 2 * n + 5 := by omega
      have : (B : ℝ) ≤ 2 * n + 5 := by exact_mod_cast this
      linarith
    have hn2 : (((B : ℝ) - 5) / 2) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hnR 2
    have hlt : (53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2 < ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hBB : (2 : ℝ) ^ 118 * B ≤ B * B := mul_le_mul_of_nonneg_right hx hx0.le
      have : (53 + 2 * Real.log ((B : ℝ) / B1)) * B ≤ (57 + B / 8) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hx0.le
      nlinarith
    have hm : ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ < n ^ 2 :=
      (Nat.floor_lt' (by positivity)).2 hlt
    have hs : Nat.sqrt ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ < n :=
      Nat.sqrt_lt'.2 hm
    omega
theorem mkRow_gate : ∀ J, mxGateLevel ≤ (mkRow S0 r0).k J := by
  rw [mxGateLevel_def]
  intro J
  cases J with
  | zero =>
    show 2 ^ 80 ≤ 45 * S0 / 1000
    have h := hR.1
    rw [show (2 : ℕ) ^ 122 = 2 ^ 42 * 2 ^ 80 by norm_num] at h
    have h42 : 2 ^ 42 ≥ 1000 := by norm_num
    generalize (2 : ℕ) ^ 80 = P at h ⊢
    generalize (2 : ℕ) ^ 42 = Q at h h42
    nlinarith [Nat.div_mul_le_self (45 * S0) 1000, Nat.lt_div_mul_add (a := 45 * S0)
      (show 0 < 1000 by norm_num)]
  | succ J =>
    show 2 ^ 80 ≤ ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1)
    have := dmax_add_le_floor hR J
    omega

theorem mkRow_k_le : ∀ J,
    (mkRow S0 r0).k J ≤ (mkRow S0 r0).k (J + 1) + (mkRow S0 r0).dmaxB (J + 1) := by
  intro J
  have hfl := dmax_add_le_floor hR J
  have hsplit : dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) =
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) J + (mkRow S0 r0).dmaxB (J + 1) := by
    rw [dmaxOf, sum_range_succ, ← dmaxOf]; rfl
  have hk1 : (mkRow S0 r0).k (J + 1) = ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) := rfl
  rw [hk1]
  rcases J with _ | J
  · have hk0 : (mkRow S0 r0).k 0 = 45 * S0 / 1000 := rfl
    have hb1 : 150 * S0 / 1000 ≤ 2 * (mkRow S0 r0).dmaxB (0 + 1) + 1 := by
      simp only [Sched.dmaxB, mkRow, winHi, rowBlocks, zero_add]
      omega
    rw [hk0]
    omega
  · have hk0 : (mkRow S0 r0).k (J + 1) = ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
        dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) := rfl
    have hmono : ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ ≤
        ⌊((sumUpTo (rowBlocks S0) (J + 1) : ℝ) - 40) / L3⌋₊ := by
      refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ (lt_trans one_pos one_lt_L3).le)
      have : sumUpTo (rowBlocks S0) J ≤ sumUpTo (rowBlocks S0) (J + 1) := by
        have e : sumUpTo (rowBlocks S0) (J + 1) =
            sumUpTo (rowBlocks S0) J + rowBlocks S0 (J + 1) := by
          rw [sumUpTo, sum_range_succ, ← sumUpTo]
        omega
      have : (sumUpTo (rowBlocks S0) J : ℝ) ≤ sumUpTo (rowBlocks S0) (J + 1) := by
        exact_mod_cast this
      linarith
    rw [hk0]
    omega
theorem mkRow_pack : ∀ J, 3 ^ ((mkRow S0 r0).k (J + 1) + (mkRow S0 r0).dmaxB (J + 1) +
    (mkRow S0 r0).dmaxF J) * 2 ^ 40 ≤ 2 ^ (mkRow S0 r0).S J := by
  intro J
  have hfl := dmax_add_le_floor hR J
  have hsplit : dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) =
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) J + (mkRow S0 r0).dmaxB (J + 1) := by
    rw [dmaxOf, sum_range_succ, ← dmaxOf]; rfl
  have hk1 : (mkRow S0 r0).k (J + 1) = ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) := rfl
  have hdF : (mkRow S0 r0).dmaxF J = dmaxOf (rowBlocks S0) (rowRadii S0 r0) J := rfl
  have hSJ : (mkRow S0 r0).S J = sumUpTo (rowBlocks S0) J := rfl
  have he : (mkRow S0 r0).k (J + 1) + (mkRow S0 r0).dmaxB (J + 1) + (mkRow S0 r0).dmaxF J =
      ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ := by
    rw [hk1, hdF]; omega
  rw [he, hSJ]
  refine three_pow_mul_le_of ?_
  have hS40 : (40 : ℝ) ≤ sumUpTo (rowBlocks S0) J := by
    have : 40 ≤ sumUpTo (rowBlocks S0) J := by
      have h0 : S0 ≤ sumUpTo (rowBlocks S0) J := by
        rw [sumUpTo, sum_range_succ', show rowBlocks S0 0 = S0 from rfl]; omega
      exact le_trans (le_trans (by norm_num) hR.1) h0
    exact_mod_cast this
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have := Nat.floor_le (show (0 : ℝ) ≤ ((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3 by
    apply div_nonneg _ hL3.le; linarith)
  rw [le_div_iff₀ hL3] at this
  linarith
theorem mkRow_offTail : ∀ J, 3 ^ ((mkRow S0 r0).dmaxF J + (mkRow S0 r0).B (J + 1)) * 2 ^ (101 + J) ≤
    2 ^ ((mkRow S0 r0).S J + (mkRow S0 r0).B (J + 1)) := by
  intro J
  refine three_pow_mul_two_pow_le ?_
  have h1 : 2 * (mkRow S0 r0).dmaxF J ≤ (mkRow S0 r0).S J + 2 * radSum (mkRow S0 r0).r J :=
    two_mul_dmaxOf_le _ _ J
  have h2 : 2 ^ 9 * radSum (mkRow S0 r0).r J ≤ 2 ^ 9 * r0 + (mkRow S0 r0).S J := radSum_le hR J
  have h3 : 4 * (mkRow S0 r0).B (J + 1) ≤ (mkRow S0 r0).S J := four_rowBlocks_le hR J
  have hJ : (J + 1) * 2 ^ 118 ≤ (mkRow S0 r0).S J := by
    have := Finset.card_nsmul_le_sum (range (J + 1)) (rowBlocks S0) (2 ^ 118)
      (fun j _ => rowBlocks_ge hR j)
    rwa [card_range, smul_eq_mul] at this
  have hS0 : 2 ^ 122 ≤ (mkRow S0 r0).S J := by
    have : S0 ≤ (mkRow S0 r0).S J := by
      show S0 ≤ sumUpTo (rowBlocks S0) J
      rw [sumUpTo, sum_range_succ', show rowBlocks S0 0 = S0 from rfl]; omega
    exact hR.1.trans this
  have hr0 := hR.2.2.2
  have h1' : (2 * (mkRow S0 r0).dmaxF J : ℝ) ≤ (mkRow S0 r0).S J + 2 * radSum (mkRow S0 r0).r J := by
    exact_mod_cast h1
  have h2' : (2 ^ 9 * radSum (mkRow S0 r0).r J : ℝ) ≤ 2 ^ 9 * r0 + (mkRow S0 r0).S J := by
    exact_mod_cast h2
  have h3' : (4 * (mkRow S0 r0).B (J + 1) : ℝ) ≤ (mkRow S0 r0).S J := by exact_mod_cast h3
  have hJ' : ((J + 1) * 2 ^ 118 : ℝ) ≤ (mkRow S0 r0).S J := by exact_mod_cast hJ
  have hS0' : (2 ^ 122 : ℝ) ≤ (mkRow S0 r0).S J := by exact_mod_cast hS0
  have hr0' : (r0 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr0
  have hL3' := L3_lt
  have hd := mul_le_mul_of_nonneg_left hL3'.le (Nat.cast_nonneg (α := ℝ) ((mkRow S0 r0).dmaxF J))
  have hb := mul_le_mul_of_nonneg_left hL3'.le (Nat.cast_nonneg (α := ℝ) ((mkRow S0 r0).B (J + 1)))
  push_cast
  linarith
theorem mkRow_r0_sq : 8 * (mkRow S0 r0).B 0 ≤ (mkRow S0 r0).r 0 ^ 2 := hR.2.2.1
theorem mkRow_dmin0 : 8 ≤ (mkRow S0 r0).dminB 0 := by
  show 8 ≤ (S0 + 1 - 2 * r0) / 2
  have := two_r0_add_le hR
  omega

theorem mkRow_lmax_ge : ∀ J, 1 ≤ J → 1 ≤ (mkRow S0 r0).lmax J := by
  intro J _
  show 1 ≤ mu * rowBlocks S0 (J + 1) +
    L3 * (2 * radSum (rowRadii S0 r0) J + 2 * radSum (rowRadii S0 r0) (J + 1)) + 4
  have h1 : 0 ≤ mu * rowBlocks S0 (J + 1) := mul_nonneg mu_pos.le (Nat.cast_nonneg _)
  have h2 : 0 ≤ L3 * (2 * radSum (rowRadii S0 r0) J + 2 * radSum (rowRadii S0 r0) (J + 1) : ℝ) :=
    mul_nonneg (lt_trans one_pos one_lt_L3).le (by positivity)
  linarith
/-- Radii are tiny: `2^40 r_j ≤ B_j` for `j ≥ 1`. -/
theorem rowRadii_le40 : ∀ j, 1 ≤ j → 2 ^ 40 * rowRadii S0 r0 j ≤ rowBlocks S0 j
  | j + 1, _ => by
    show 2 ^ 40 * (Nat.sqrt ⌊(53 + 2 * Real.log ((rowBlocks S0 (j + 1) : ℝ) / rowBlocks S0 1)) *
      rowBlocks S0 (j + 1) / 2⌋₊ + 2) ≤ rowBlocks S0 (j + 1)
    set B := rowBlocks S0 (j + 1) with hBdef
    set B1 := rowBlocks S0 1 with hB1def
    have hB : 2 ^ 118 ≤ B := rowBlocks_ge hR (j + 1)
    have hB1 : 2 ^ 118 ≤ B1 := rowBlocks_one_ge hR
    have hB16 : 2 ^ 50 ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hB
    set n := B / 2 ^ 40 - 2 with hn
    have hn1 : 1 ≤ n := by
      have : 2 ^ 50 / 2 ^ 40 ≤ B / 2 ^ 40 := Nat.div_le_div_right hB16
      have h2 : (2 : ℕ) ^ 50 / 2 ^ 40 = 2 ^ 10 := by norm_num
      omega
    have hx : (2 : ℝ) ^ 118 ≤ B := by exact_mod_cast hB
    have hx1 : (1 : ℝ) ≤ B1 := by exact_mod_cast le_trans Nat.one_le_two_pow hB1
    have hx0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hx
    have hlog : Real.log ((B : ℝ) / B1) ≤ B / 2 ^ 90 + 62 := by
      refine le_trans (Real.log_le_log (by positivity) (div_le_self hx0.le hx1)) ?_
      exact log_le_div90_add hx0
    have hnR : ((B : ℝ) - 3 * 2 ^ 40) / 2 ^ 40 ≤ n := by
      have : B ≤ 2 ^ 40 * n + 3 * 2 ^ 40 := by
        have := Nat.lt_div_mul_add (a := B) (show 0 < 2 ^ 40 by positivity)
        rw [hn]
        have : 2 ≤ B / 2 ^ 40 := by omega
        rw [Nat.mul_sub, mul_comm (2 ^ 40) (B / 2 ^ 40)]
        omega
      have : (B : ℝ) ≤ 2 ^ 40 * n + 3 * 2 ^ 40 := by exact_mod_cast this
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hn2 : (((B : ℝ) - 3 * 2 ^ 40) / 2 ^ 40) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by apply div_nonneg _ (by norm_num); linarith) hnR 2
    have hlt : (53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2 < ((n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hBB : (2 : ℝ) ^ 118 * B ≤ B * B := mul_le_mul_of_nonneg_right hx hx0.le
      have : (53 + 2 * Real.log ((B : ℝ) / B1)) * B ≤ (177 + B / 2 ^ 89) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hx0.le
      nlinarith
    have hm : ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ < n ^ 2 :=
      (Nat.floor_lt' (by positivity)).2 hlt
    have hs : Nat.sqrt ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ < n :=
      Nat.sqrt_lt'.2 hm
    have : 2 ^ 40 * (B / 2 ^ 40) ≤ B := Nat.mul_div_le B (2 ^ 40)
    have : 2 ^ 40 * (Nat.sqrt ⌊(53 + 2 * Real.log ((B : ℝ) / B1)) * B / 2⌋₊ + 2) ≤
        2 ^ 40 * (B / 2 ^ 40) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- `2^40 R_J ≤ 2^40 r_0 + S_J`. -/
theorem radSum_le40 : ∀ J, 2 ^ 40 * radSum (rowRadii S0 r0) J ≤
    2 ^ 40 * r0 + sumUpTo (rowBlocks S0) J := by
  intro J
  induction J with
  | zero => simp only [radSum, sumUpTo]; show 2 ^ 40 * r0 ≤ 2 ^ 40 * r0 + S0; omega
  | succ J ih =>
    rw [radSum, sum_range_succ, ← radSum, sumUpTo, sum_range_succ, ← sumUpTo]
    have := rowRadii_le40 hR (J + 1) (by omega)
    rw [mul_add]
    omega

omit hR in
theorem S0_le_sum (J : ℕ) : S0 ≤ sumUpTo (rowBlocks S0) J := by
  rw [sumUpTo, sum_range_succ', show rowBlocks S0 0 = S0 from rfl]; omega

/-- `2^35 R_{J+1} ≤ B_{J+1}`. -/
theorem radSum_succ_le (J : ℕ) :
    ((radSum (rowRadii S0 r0) (J + 1) : ℕ) : ℝ) ≤ (rowBlocks S0 (J + 1) : ℝ) / 2 ^ 35 := by
  have h1 := radSum_le40 hR (J + 1)
  have h2 := sum_le_next S0 (le_trans (by norm_num) hR.1) J
  have hS1 : sumUpTo (rowBlocks S0) (J + 1) = sumUpTo (rowBlocks S0) J + rowBlocks S0 (J + 1) := by
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
  rw [hS1] at h1
  have hB := rowBlocks_ge hR (J + 1)
  have hr0 := hR.2.2.2
  have h1' : (2 ^ 40 * radSum (rowRadii S0 r0) (J + 1) : ℝ) ≤
      2 ^ 40 * r0 + (sumUpTo (rowBlocks S0) J + rowBlocks S0 (J + 1)) := by exact_mod_cast h1
  have h2' : (11 * sumUpTo (rowBlocks S0) J : ℝ) ≤ 100 * rowBlocks S0 (J + 1) := by
    exact_mod_cast h2
  have hB' : (2 : ℝ) ^ 118 ≤ rowBlocks S0 (J + 1) := by exact_mod_cast hB
  have hr0' : (r0 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr0
  rw [le_div_iff₀ (by norm_num)]
  linarith


omit hR in
/-- `B_{J+1} ≤ ℓmax_J / μ`. -/
theorem lam_ge (J : ℕ) : ((mkRow S0 r0).B (J + 1) : ℝ) ≤ (mkRow S0 r0).lmax J / mu := by
  have hl : (mkRow S0 r0).lmax J = mu * (mkRow S0 r0).B (J + 1) +
      L3 * (2 * radSum (mkRow S0 r0).r J + 2 * radSum (mkRow S0 r0).r (J + 1)) + 4 := rfl
  rw [le_div_iff₀ mu_pos, hl]
  have h2 : 0 ≤ L3 * (2 * radSum (mkRow S0 r0).r J + 2 * radSum (mkRow S0 r0).r (J + 1) : ℝ) :=
    mul_nonneg (lt_trans one_pos one_lt_L3).le (by positivity)
  linarith

/-- `ℓmax_J / μ ≤ B_{J+1} (1 + 2^-29)`. -/
theorem lam_le (J : ℕ) : (mkRow S0 r0).lmax J / mu ≤
    (mkRow S0 r0).B (J + 1) + (mkRow S0 r0).B (J + 1) / 2 ^ 29 := by
  have hl : (mkRow S0 r0).lmax J = mu * (mkRow S0 r0).B (J + 1) +
      L3 * (2 * radSum (mkRow S0 r0).r J + 2 * radSum (mkRow S0 r0).r (J + 1)) + 4 := rfl
  have hR1 := radSum_succ_le hR J
  have hRR : (radSum (rowRadii S0 r0) J : ℝ) ≤ radSum (rowRadii S0 r0) (J + 1) := by
    exact_mod_cast radSum_le_succ _ J
  have hB' : (2 : ℝ) ^ 118 ≤ rowBlocks S0 (J + 1) := by exact_mod_cast rowBlocks_ge hR (J + 1)
  have hmu := mu_gt
  have hL := L3_lt
  rw [div_le_iff₀ mu_pos, hl]
  change mu * (rowBlocks S0 (J + 1) : ℝ) + L3 * (2 * (radSum (rowRadii S0 r0) J : ℝ) +
    2 * radSum (rowRadii S0 r0) (J + 1)) + 4 ≤
    ((rowBlocks S0 (J + 1) : ℝ) + (rowBlocks S0 (J + 1) : ℝ) / 2 ^ 29) * mu
  have h0 : (0 : ℝ) ≤ radSum (rowRadii S0 r0) J := Nat.cast_nonneg _
  have hX : L3 * (2 * (radSum (rowRadii S0 r0) J : ℝ) + 2 * radSum (rowRadii S0 r0) (J + 1)) ≤
      1.585 * (4 * ((rowBlocks S0 (J + 1) : ℝ) / 2 ^ 35)) :=
    mul_le_mul hL.le (by linarith) (by positivity) (by norm_num)
  have hY : 0.2075 * ((rowBlocks S0 (J + 1) : ℝ) / 2 ^ 29) ≤
      mu * ((rowBlocks S0 (J + 1) : ℝ) / 2 ^ 29) :=
    mul_le_mul_of_nonneg_right hmu.le (by positivity)
  nlinarith

/-- `m_J ≤ B_{J+1} / 2^50`. -/
theorem mT_le (J : ℕ) : ((mkRow S0 r0).mT J : ℝ) ≤ (mkRow S0 r0).B (J + 1) / 2 ^ 50 := by
  have hW : (mkRow S0 r0).W J ≤ 2 * radSum (rowRadii S0 r0) J + 1 := by
    have := dmaxOf_le_dminOf_add (rowBlocks S0) (rowRadii S0 r0) J
    show dmaxOf (rowBlocks S0) (rowRadii S0 r0) J - dminOf (rowBlocks S0) (rowRadii S0 r0) J + 1 ≤ _
    omega
  have hW0 : (mkRow S0 r0).W J ≠ 0 := by
    show dmaxOf (rowBlocks S0) (rowRadii S0 r0) J - dminOf (rowBlocks S0) (rowRadii S0 r0) J + 1 ≠ 0
    omega
  have hpow := Nat.pow_log_le_self 2 hW0
  have haux := nat_aux_log (Nat.log 2 ((mkRow S0 r0).W J))
  have hm : 2 ^ 50 * (mkRow S0 r0).mT J ≤ 2 * radSum (rowRadii S0 r0) J + 1 + 2 ^ 60 := by
    show 2 ^ 50 * (Nat.log 2 ((mkRow S0 r0).W J) + 101) ≤ _
    omega
  have hm' : (2 ^ 50 * (mkRow S0 r0).mT J : ℝ) ≤ 2 * radSum (rowRadii S0 r0) J + 1 + 2 ^ 60 := by
    exact_mod_cast hm
  have hR1 := radSum_succ_le hR J
  have hRR : (radSum (rowRadii S0 r0) J : ℝ) ≤ radSum (rowRadii S0 r0) (J + 1) := by
    exact_mod_cast radSum_le_succ _ J
  have hB' : (2 : ℝ) ^ 118 ≤ rowBlocks S0 (J + 1) := by exact_mod_cast rowBlocks_ge hR (J + 1)
  change (((mkRow S0 r0).mT J : ℕ) : ℝ) ≤ (rowBlocks S0 (J + 1) : ℝ) / 2 ^ 50
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- `μ ζ_J ≤ (ℓmax_J / μ) / 2^22`. -/
theorem mu_zeta_le (J : ℕ) : mu * (mkRow S0 r0).zeta J ≤ (mkRow S0 r0).lmax J / mu / 2 ^ 22 := by
  have hz : (mkRow S0 r0).zeta J = (mu + (mkRow S0 r0).mT J + L3 *
      √(((mkRow S0 r0).mT J : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu))) / mu := rfl
  rw [hz, mul_div_cancel₀ _ mu_pos.ne']
  set lam := (mkRow S0 r0).lmax J / mu with hlam
  set m : ℝ := (((mkRow S0 r0).mT J : ℕ) : ℝ) with hmdef
  have hge := lam_ge (S0 := S0) (r0 := r0) J
  have hm := mT_le hR J
  have hB' : (2 : ℝ) ^ 118 ≤ (mkRow S0 r0).B (J + 1) := by exact_mod_cast rowBlocks_ge hR (J + 1)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam0 : 0 ≤ lam := le_trans (by linarith) hge
  have hsq : √(m * Real.log 2 * lam) ≤ lam / 2 ^ 25 := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hlam0 (by norm_num), ?_⟩
    have hml : m ≤ lam / 2 ^ 50 := by linarith
    have : m * Real.log 2 ≤ lam / 2 ^ 50 := by
      have := mul_le_mul hml hl2.le hl2'.le (div_nonneg hlam0 (by norm_num))
      linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ lam by linarith)
    rw [div_pow]
    nlinarith
  have hL := L3_lt
  have hmu := mu_lt
  have h3 : L3 * √(m * Real.log 2 * lam) ≤ 1.585 * (lam / 2 ^ 25) :=
    mul_le_mul hL.le hsq (Real.sqrt_nonneg _) (by norm_num)
  linarith

theorem rowZeta_le (J : ℕ) : (mkRow S0 r0).zeta J ≤ (mkRow S0 r0).lmax J / mu := by
  have h := mu_zeta_le hR J
  have hge := lam_ge (S0 := S0) (r0 := r0) J
  have hB0 : (0 : ℝ) ≤ (mkRow S0 r0).B (J + 1) := Nat.cast_nonneg _
  have hmu := mu_gt
  have : mu * (mkRow S0 r0).zeta J ≤ mu * ((mkRow S0 r0).lmax J / mu) := by
    have := mul_le_mul_of_nonneg_right hmu.le (show 0 ≤ (mkRow S0 r0).lmax J / mu by linarith)
    linarith
  exact le_of_mul_le_mul_left this mu_pos

omit hR in
theorem zeta_nonneg (J : ℕ) : 0 ≤ (mkRow S0 r0).zeta J := by
  have hz : (mkRow S0 r0).zeta J = (mu + (mkRow S0 r0).mT J + L3 *
      √(((mkRow S0 r0).mT J : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu))) / mu := rfl
  rw [hz]
  have := (lt_trans one_pos one_lt_L3).le
  exact div_nonneg (by have := mu_pos; positivity) mu_pos.le

/-- `ζ_J ≤ 5 (ℓmax_J/μ) / 2^22`. -/
theorem zeta_le_small (J : ℕ) : (mkRow S0 r0).zeta J ≤ 5 * ((mkRow S0 r0).lmax J / mu) / 2 ^ 22 := by
  have h := mu_zeta_le hR J
  have h0 := zeta_nonneg (S0 := S0) (r0 := r0) J
  have hmu := mu_gt
  have : 0.2075 * (mkRow S0 r0).zeta J ≤ mu * (mkRow S0 r0).zeta J :=
    mul_le_mul_of_nonneg_right hmu.le h0
  linarith

theorem rowTpack : ∀ J, 1 ≤ J → 3 ^ ((mkRow S0 r0).k J + (mkRow S0 r0).dT J +
    (mkRow S0 r0).dmaxF J) * 2 ^ 40 ≤ 2 ^ (mkRow S0 r0).S J := by
  intro J hJ
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hfl := dmax_add_le_floor hR J
  have hk1 : (mkRow S0 r0).k (J + 1) = ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) := rfl
  have hdF : (mkRow S0 r0).dmaxF (J + 1) = dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) := rfl
  have he : (mkRow S0 r0).k (J + 1) + (mkRow S0 r0).dT (J + 1) + (mkRow S0 r0).dmaxF (J + 1) =
      ⌊((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3⌋₊ + (mkRow S0 r0).dT (J + 1) := by
    rw [hk1, hdF]; omega
  rw [he]
  refine three_pow_mul_le_of ?_
  have hSJ : (mkRow S0 r0).S (J + 1) = sumUpTo (rowBlocks S0) J + rowBlocks S0 (J + 1) := by
    show sumUpTo (rowBlocks S0) (J + 1) = _
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
  rw [hSJ]
  have hS40 : (40 : ℝ) ≤ sumUpTo (rowBlocks S0) J := by
    have : 40 ≤ sumUpTo (rowBlocks S0) J :=
      le_trans (le_trans (by norm_num) hR.1) (S0_le_sum J)
    exact_mod_cast this
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hF := Nat.floor_le (show (0 : ℝ) ≤ ((sumUpTo (rowBlocks S0) J : ℝ) - 40) / L3 by
    apply div_nonneg _ hL3.le; linarith)
  rw [le_div_iff₀ hL3] at hF
  -- the terminal odd-count bound
  set lam := (mkRow S0 r0).lmax (J + 1) / mu with hlam
  have hlm : (mkRow S0 r0).lmax (J + 1) = mu * lam := by
    rw [hlam, mul_div_cancel₀ _ mu_pos.ne']
  have hX : (mkRow S0 r0).lmax (J + 1) * (1 / mu - 1) + (mkRow S0 r0).zeta (J + 1) =
      lam - mu * lam + (mkRow S0 r0).zeta (J + 1) := by
    have : mu * lam * (1 / mu - 1) = lam - mu * lam := by
      rw [mul_sub, mul_one, mul_comm mu lam, mul_assoc, mul_one_div_cancel mu_pos.ne', mul_one]
    rw [hlm, this]

  have hz := zeta_le_small hR (J + 1)
  have hz0 := zeta_nonneg (S0 := S0) (r0 := r0) (J + 1)
  have hge := lam_ge (S0 := S0) (r0 := r0) (J + 1)
  have hle := lam_le hR (J + 1)
  rw [← hlam] at hz hge hle
  have hB0 : (0 : ℝ) ≤ (mkRow S0 r0).B (J + 1 + 1) := Nat.cast_nonneg _
  have hlam0 : 0 ≤ lam := le_trans hB0 hge
  have hmu := mu_gt
  have hmulam : 0.2075 * lam ≤ mu * lam := mul_le_mul_of_nonneg_right hmu.le hlam0
  have hXn : 0 ≤ (mkRow S0 r0).lmax (J + 1) * (1 / mu - 1) + (mkRow S0 r0).zeta (J + 1) := by
    rw [hX]; have := mu_lt_one; nlinarith
  have hdT : ((mkRow S0 r0).dT (J + 1) : ℝ) <
      ((mkRow S0 r0).lmax (J + 1) * (1 / mu - 1) + (mkRow S0 r0).zeta (J + 1)) / L3 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hXn hL3.le)
  rw [hX] at hdT
  have hdT' : ((mkRow S0 r0).dT (J + 1) : ℝ) * L3 < lam - mu * lam + (mkRow S0 r0).zeta (J + 1) + L3 := by
    have := (lt_div_iff₀ hL3).1 (show ((mkRow S0 r0).dT (J + 1) : ℝ) - 1 <
      (lam - mu * lam + (mkRow S0 r0).zeta (J + 1)) / L3 by linarith)
    linarith
  have hBn : (100 * rowBlocks S0 (J + 2) : ℝ) ≤ 111 * rowBlocks S0 (J + 1) + 99 := by
    have : 100 * rowBlocks S0 (J + 2) ≤ 111 * rowBlocks S0 (J + 1) + 99 := by
      show 100 * ((111 * rowBlocks S0 (J + 1) + 99) / 100) ≤ _; omega
    exact_mod_cast this
  have hB1 : (2 : ℝ) ^ 118 ≤ rowBlocks S0 (J + 1) := by exact_mod_cast rowBlocks_ge hR (J + 1)
  change lam ≤ (rowBlocks S0 (J + 2) : ℝ) + (rowBlocks S0 (J + 2) : ℝ) / 2 ^ 29 at hle
  have hL := L3_lt
  have hmu' : 1 - L3 / 2 = mu := rfl
  push_cast
  linarith

theorem rowToff : ∀ J, 1 ≤ J → ∀ N : ℕ,
    (N : ℝ) ≤ (mkRow S0 r0).lmax J / mu + (mkRow S0 r0).zeta J →
    3 ^ N * 3 ^ (mkRow S0 r0).dmaxF J * 2 ^ 10 ≤ 2 ^ N * 2 ^ (mkRow S0 r0).S J := by
  intro J _ N hN
  rw [← pow_add, ← pow_add]
  refine three_pow_mul_two_pow_le ?_
  have h1 : 2 * (mkRow S0 r0).dmaxF J ≤ (mkRow S0 r0).S J + 2 * radSum (mkRow S0 r0).r J :=
    two_mul_dmaxOf_le _ _ J
  have h3 : 4 * (mkRow S0 r0).B (J + 1) ≤ (mkRow S0 r0).S J := four_rowBlocks_le hR J
  have hS0 : 2 ^ 122 ≤ (mkRow S0 r0).S J := hR.1.trans (S0_le_sum J)
  have h1' : (2 * (mkRow S0 r0).dmaxF J : ℝ) ≤ (mkRow S0 r0).S J + 2 * radSum (mkRow S0 r0).r J := by
    exact_mod_cast h1
  have h3' : (4 * (mkRow S0 r0).B (J + 1) : ℝ) ≤ (mkRow S0 r0).S J := by exact_mod_cast h3
  have hS0' : (2 ^ 122 : ℝ) ≤ (mkRow S0 r0).S J := by exact_mod_cast hS0
  have hR1 := radSum_succ_le hR J
  have hRR : (radSum (rowRadii S0 r0) J : ℝ) ≤ radSum (rowRadii S0 r0) (J + 1) := by
    exact_mod_cast radSum_le_succ _ J
  have hz := zeta_le_small hR J
  have hle := lam_le hR J
  have hge := lam_ge (S0 := S0) (r0 := r0) J
  have hB0 : (0 : ℝ) ≤ (mkRow S0 r0).B (J + 1) := Nat.cast_nonneg _
  have hL := L3_lt
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (mkRow S0 r0).dmaxF J := Nat.cast_nonneg _
  have hNL := mul_le_mul_of_nonneg_left hL.le hN0
  have hdL := mul_le_mul_of_nonneg_left hL.le hd0
  change ((radSum (rowRadii S0 r0) (J + 1) : ℕ) : ℝ) ≤ ((mkRow S0 r0).B (J + 1) : ℝ) / 2 ^ 35 at hR1
  change (2 * (mkRow S0 r0).dmaxF J : ℝ) ≤ (mkRow S0 r0).S J +
    2 * ((radSum (rowRadii S0 r0) J : ℕ) : ℝ) at h1'
  push_cast
  linarith

theorem mkRow_zeta_le : ∀ J, 1 ≤ J → (mkRow S0 r0).zeta J ≤ (mkRow S0 r0).lmax J / mu :=
  fun J _ => rowZeta_le hR J
theorem mkRow_hoeff : ∀ J, 1 ≤ J →
    L3 * √(((mkRow S0 r0).mT J : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu)) ≤
      mu * (mkRow S0 r0).zeta J - mu - (mkRow S0 r0).mT J := by
  intro J _
  have hz : (mkRow S0 r0).zeta J = (mu + (mkRow S0 r0).mT J + L3 *
      √(((mkRow S0 r0).mT J : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu))) / mu := rfl
  rw [hz, mul_div_cancel₀ _ mu_pos.ne']
  linarith
theorem mkRow_mT_ge : ∀ J, 1 ≤ J → ((mkRow S0 r0).W J : ℝ) * 2 ^ 100 ≤ 2 ^ (mkRow S0 r0).mT J := by
  intro J _
  show ((mkRow S0 r0).W J : ℝ) * 2 ^ 100 ≤ 2 ^ (Nat.log 2 ((mkRow S0 r0).W J) + 101)
  have h : (mkRow S0 r0).W J < 2 ^ (Nat.log 2 ((mkRow S0 r0).W J) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h' : ((mkRow S0 r0).W J : ℝ) ≤ 2 ^ (Nat.log 2 ((mkRow S0 r0).W J) + 1) := by
    exact_mod_cast h.le
  rw [show Nat.log 2 ((mkRow S0 r0).W J) + 101 = Nat.log 2 ((mkRow S0 r0).W J) + 1 + 100 by ring,
    pow_add]
  exact mul_le_mul_of_nonneg_right h' (by positivity)
theorem mkRow_dT_ge : ∀ J, 1 ≤ J →
    ((mkRow S0 r0).lmax J * (1 / mu - 1) + (mkRow S0 r0).zeta J) / L3 ≤ (mkRow S0 r0).dT J :=
  fun _ _ => Nat.le_ceil _
theorem mkRow_tpack : ∀ J, 1 ≤ J → 3 ^ ((mkRow S0 r0).k J + (mkRow S0 r0).dT J +
    (mkRow S0 r0).dmaxF J) * 2 ^ 40 ≤ 2 ^ (mkRow S0 r0).S J := rowTpack hR
theorem mkRow_toff : ∀ J, 1 ≤ J → ∀ N : ℕ,
    (N : ℝ) ≤ (mkRow S0 r0).lmax J / mu + (mkRow S0 r0).zeta J →
    3 ^ N * 3 ^ (mkRow S0 r0).dmaxF J * 2 ^ 10 ≤ 2 ^ N * 2 ^ (mkRow S0 r0).S J := rowToff hR
theorem mkRow_overlap : ∀ J, 1 ≤ J → (mkRow S0 r0).aR (J + 1) ≤ (mkRow S0 r0).bR J := by
  intro J _
  have hS : (mkRow S0 r0).S (J + 1) = (mkRow S0 r0).S J + (mkRow S0 r0).B (J + 1) := by
    simp only [Sched.S, sumUpTo, sum_range_succ]
  have hD : (mkRow S0 r0).dminF (J + 1) = (mkRow S0 r0).dminF J + (mkRow S0 r0).dminB (J + 1) := by
    simp only [Sched.dminF, sum_range_succ]
  have hW : (mkRow S0 r0).dmaxF J ≤ (mkRow S0 r0).dminF J + 2 * radSum (mkRow S0 r0).r J :=
    dmaxOf_le_dminOf_add _ _ J
  have hB : (mkRow S0 r0).B (J + 1) ≤ 2 * (mkRow S0 r0).dminB (J + 1) + 2 * (mkRow S0 r0).r (J + 1) := by
    simp only [Sched.dminB, winLo]; omega
  have hr : (mkRow S0 r0).r (J + 1) ≤ radSum (mkRow S0 r0).r (J + 1) := by
    simp only [radSum, sum_range_succ]; omega
  have hl : (mkRow S0 r0).lmax J = mu * (mkRow S0 r0).B (J + 1) +
      L3 * (2 * radSum (mkRow S0 r0).r J + 2 * radSum (mkRow S0 r0).r (J + 1)) + 4 := rfl
  have hRR : radSum (mkRow S0 r0).r J ≤ radSum (mkRow S0 r0).r (J + 1) := by
    simp only [radSum, sum_range_succ]; omega
  simp only [Sched.aR, Sched.bR]
  rw [hS, hD, hl, mu]
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hW' : ((mkRow S0 r0).dmaxF J : ℝ) ≤ (mkRow S0 r0).dminF J + 2 * radSum (mkRow S0 r0).r J := by
    exact_mod_cast hW
  have hB' : ((mkRow S0 r0).B (J + 1) : ℝ) ≤
      2 * (mkRow S0 r0).dminB (J + 1) + 2 * (mkRow S0 r0).r (J + 1) := by exact_mod_cast hB
  have hr' : ((mkRow S0 r0).r (J + 1) : ℝ) ≤ radSum (mkRow S0 r0).r (J + 1) := by exact_mod_cast hr
  have hRR' : (radSum (mkRow S0 r0).r J : ℝ) ≤ radSum (mkRow S0 r0).r (J + 1) := by
    exact_mod_cast hRR
  have h1 := mul_le_mul_of_nonneg_left hW' hL3.le
  have h2 := mul_le_mul_of_nonneg_left hB' hL3.le
  have h3 := mul_le_mul_of_nonneg_left hr' hL3.le
  push_cast
  nlinarith

theorem mkRow_grow : ∀ J, 1 ≤ J → (mkRow S0 r0).aR J + 1 ≤ (mkRow S0 r0).aR (J + 1) := by
  intro J _
  have hS : (mkRow S0 r0).S (J + 1) = (mkRow S0 r0).S J + (mkRow S0 r0).B (J + 1) := by
    simp only [Sched.S, sumUpTo, sum_range_succ]
  have hD : (mkRow S0 r0).dminF (J + 1) = (mkRow S0 r0).dminF J + (mkRow S0 r0).dminB (J + 1) := by
    simp only [Sched.dminF, sum_range_succ]
  have hB : 2 * (mkRow S0 r0).dminB (J + 1) ≤ (mkRow S0 r0).B (J + 1) + 1 := by
    simp only [Sched.dminB, winLo]; omega
  have hB8 : 16 ≤ (mkRow S0 r0).B (J + 1) := le_trans (by norm_num) (rowBlocks_ge hR (J + 1))
  simp only [Sched.aR]
  rw [hS, hD]
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hL3' := L3_lt
  have hB' : (2 * (mkRow S0 r0).dminB (J + 1) : ℝ) ≤ (mkRow S0 r0).B (J + 1) + 1 := by
    exact_mod_cast hB
  have hB8' : (16 : ℝ) ≤ (mkRow S0 r0).B (J + 1) := by exact_mod_cast hB8
  have h0 : (0 : ℝ) ≤ (mkRow S0 r0).dminB (J + 1) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hL3'.le h0
  push_cast
  nlinarith
theorem B1_facts : 37249 * 2 ^ 104 ≤ rowBlocks S0 1 ∧ rowBlocks S0 1 ≤ 2 ^ 122 ∧
    1000 * rowBlocks S0 1 ≤ 150 * S0 := by
  show 37249 * 2 ^ 104 ≤ 150 * S0 / 1000 ∧ 150 * S0 / 1000 ≤ 2 ^ 122 ∧
    1000 * (150 * S0 / 1000) ≤ 150 * S0
  have h1 := hR.1
  have h2 := hR.2.1
  rw [show (2 : ℕ) ^ 122 = 2 ^ 18 * 2 ^ 104 by norm_num] at h1 ⊢
  rw [show (2 : ℕ) ^ 124 = 2 ^ 20 * 2 ^ 104 by norm_num] at h2
  generalize (2 : ℕ) ^ 104 = P at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  omega

theorem s1_ge : (193 * 2 ^ 52 : ℝ) ≤ √(rowBlocks S0 1 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
  have := (B1_facts hR).1
  have : ((37249 * 2 ^ 104 : ℕ) : ℝ) ≤ rowBlocks S0 1 := by exact_mod_cast this
  push_cast at this
  nlinarith

theorem log_ratio_nonneg (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ Real.log ((rowBlocks S0 j : ℝ) / rowBlocks S0 1) := by
  apply Real.log_nonneg
  have h1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  rw [le_div_iff₀ h1, one_mul]
  exact_mod_cast rowBlocks_one_le S0 j hj

theorem gOf_ge (j : ℕ) (hj : 1 ≤ j) : 1600 ≤ gOf S0 j := by
  have := log_ratio_nonneg hR j hj
  have hB : (2 : ℝ) ^ 118 ≤ rowBlocks S0 j := by exact_mod_cast rowBlocks_ge hR j
  unfold gOf
  nlinarith

theorem gOf_succ (J : ℕ) (hJ : 1 ≤ J) : 1.1025 * gOf S0 J ≤ gOf S0 (J + 1) := by
  have h0 := log_ratio_nonneg hR J hJ
  have hBn : (111 * rowBlocks S0 J : ℝ) ≤ 100 * rowBlocks S0 (J + 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have : 111 * rowBlocks S0 (i + 1) ≤ 100 * rowBlocks S0 (i + 2) := by
      show _ ≤ 100 * ((111 * rowBlocks S0 (i + 1) + 99) / 100); omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < rowBlocks S0 J := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_ge hR J)
  have hB1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  have hle : (rowBlocks S0 J : ℝ) ≤ rowBlocks S0 (J + 1) := by
    exact_mod_cast rowBlocks_le_succ S0 J hJ
  have hlog : Real.log ((rowBlocks S0 J : ℝ) / rowBlocks S0 1) ≤
      Real.log ((rowBlocks S0 (J + 1) : ℝ) / rowBlocks S0 1) :=
    Real.log_le_log (div_pos hpos hB1) (div_le_div_of_nonneg_right hle hB1.le)
  unfold gOf
  have e1 := mul_nonneg (sub_nonneg.2 hlog) (le_trans hpos.le hle)
  have e2 := mul_nonneg (show 0 ≤ 53 + 2 * Real.log ((rowBlocks S0 J : ℝ) / rowBlocks S0 1) by
    linarith) (show 0 ≤ 100 * (rowBlocks S0 (J + 1) : ℝ) - 111 * rowBlocks S0 J by linarith)
  have e3 := mul_nonneg (show 0 ≤ 53 + 2 * Real.log ((rowBlocks S0 J : ℝ) / rowBlocks S0 1) by
    linarith) hpos.le
  nlinarith

theorem rowRadii_le_sqrt (j : ℕ) (hj : 1 ≤ j) : (rowRadii S0 r0 j : ℝ) ≤ √(gOf S0 j) + 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hg0 : 0 ≤ gOf S0 (i + 1) := le_trans (by norm_num) (gOf_ge hR (i + 1) hj)
  show ((Nat.sqrt ⌊gOf S0 (i + 1)⌋₊ + 2 : ℕ) : ℝ) ≤ _
  push_cast
  have h1 : (Nat.sqrt ⌊gOf S0 (i + 1)⌋₊ : ℝ) ≤ √(⌊gOf S0 (i + 1)⌋₊ : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have h2 : √(⌊gOf S0 (i + 1)⌋₊ : ℝ) ≤ √(gOf S0 (i + 1)) := Real.sqrt_le_sqrt (Nat.floor_le hg0)
  linarith

/-- The radii sum geometrically: `R_J ≤ r_0 + 22 √g_J`. -/
theorem radSum_le_sqrt : ∀ J, 1 ≤ J →
    (radSum (rowRadii S0 r0) J : ℝ) ≤ r0 + 22 * √(gOf S0 J) := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    have h1 := rowRadii_le_sqrt (r0 := r0) hR 1 le_rfl
    have hg := gOf_ge hR 1 le_rfl
    have hs : 40 ≤ √(gOf S0 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    rw [radSum, sum_range_succ, sum_range_one]
    push_cast
    show (r0 : ℝ) + _ ≤ _
    linarith
  | succ J hJ ih =>
    have h1 := rowRadii_le_sqrt (r0 := r0) hR (J + 1) (by omega)
    have hg := gOf_ge hR J hJ
    have hgs := gOf_succ hR J hJ
    have hs : 40 ≤ √(gOf S0 J) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hs' : 1.05 * √(gOf S0 J) ≤ √(gOf S0 (J + 1)) := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    rw [radSum, sum_range_succ, ← radSum]
    push_cast
    linarith

/-- `22 √g_J ≤ √B_1 (161 + 34 v)` with `v = B_J / B_1`. -/
theorem sqrt_g_le (J : ℕ) (hJ : 1 ≤ J) :
    22 * √(gOf S0 J) ≤ √(rowBlocks S0 1 : ℝ) *
      (161 + 34 * ((rowBlocks S0 J : ℝ) / rowBlocks S0 1)) := by
  have hB1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  set B1 : ℝ := (rowBlocks S0 1 : ℝ) with hB1d
  set v : ℝ := (rowBlocks S0 J : ℝ) / B1 with hvd
  have hv : 0 < v := div_pos (by exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_ge hR J)) hB1
  have hb : (rowBlocks S0 J : ℝ) = v * B1 := by rw [hvd, div_mul_cancel₀ _ hB1.ne']
  have hlog := log_le_div_e hv
  have hg0 : 0 ≤ gOf S0 J := le_trans (by norm_num) (gOf_ge hR J hJ)
  have hl0 := log_ratio_nonneg hR J hJ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hg0, Real.sq_sqrt hB1.le]
  unfold gOf
  rw [← hB1d, ← hvd, hb]
  have hpoly : 242 * (53 + 2 * (v / 2.718)) * v ≤ (161 + 34 * v) ^ 2 := by
    have h := sq_nonneg (v - 1)
    norm_num at h ⊢
    nlinarith

  have : 242 * (53 + 2 * Real.log v) * v ≤ 242 * (53 + 2 * (v / 2.718)) * v := by
    apply mul_le_mul_of_nonneg_right _ hv.le; linarith
  nlinarith

theorem mT_log_le (J : ℕ) (hJ : 1 ≤ J) :
    (((mkRow S0 r0).mT J : ℕ) : ℝ) * Real.log 2 ≤
      131.7 + (rowBlocks S0 J : ℝ) / rowBlocks S0 1 := by
  have hW : (mkRow S0 r0).W J ≤ 2 * radSum (rowRadii S0 r0) J + 1 := by
    have := dmaxOf_le_dminOf_add (rowBlocks S0) (rowRadii S0 r0) J
    show dmaxOf (rowBlocks S0) (rowRadii S0 r0) J - dminOf (rowBlocks S0) (rowRadii S0 r0) J + 1 ≤ _
    omega
  have hW0 : (mkRow S0 r0).W J ≠ 0 := by
    show dmaxOf (rowBlocks S0) (rowRadii S0 r0) J - dminOf (rowBlocks S0) (rowRadii S0 r0) J + 1 ≠ 0
    omega
  have hpow := Nat.pow_log_le_self 2 hW0
  have hpowR : (2 : ℝ) ^ (Nat.log 2 ((mkRow S0 r0).W J)) ≤
      2 * (radSum (rowRadii S0 r0) J : ℝ) + 1 := by exact_mod_cast hpow.trans hW
  have hR1 := radSum_succ_le hR J
  have hRR : (radSum (rowRadii S0 r0) J : ℝ) ≤ radSum (rowRadii S0 r0) (J + 1) := by
    exact_mod_cast radSum_le_succ _ J
  have hBn : (100 * rowBlocks S0 (J + 1) : ℝ) ≤ 111 * rowBlocks S0 J + 99 := by
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have : 100 * rowBlocks S0 (i + 2) ≤ 111 * rowBlocks S0 (i + 1) + 99 := by
      show 100 * ((111 * rowBlocks S0 (i + 1) + 99) / 100) ≤ _; omega
    exact_mod_cast this
  have hb : (2 : ℝ) ^ 118 ≤ rowBlocks S0 J := by exact_mod_cast rowBlocks_ge hR J
  have hB1le : (rowBlocks S0 1 : ℝ) ≤ 2 ^ 122 := by exact_mod_cast (B1_facts hR).2.1
  have hB1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  set v : ℝ := (rowBlocks S0 J : ℝ) / rowBlocks S0 1 with hvd
  have hv : 0 < v := div_pos (lt_of_lt_of_le (by positivity) hb) hB1
  have hbv : (rowBlocks S0 J : ℝ) = v * rowBlocks S0 1 := by rw [hvd, div_mul_cancel₀ _ hB1.ne']
  set l := Nat.log 2 ((mkRow S0 r0).W J) with hl
  have h2l : (2 : ℝ) ^ l ≤ v * 2 ^ 89 := by
    have e1 : (2 : ℝ) ^ l ≤ (rowBlocks S0 J : ℝ) / 2 ^ 33 := by linarith
    have e2 : (rowBlocks S0 J : ℝ) ≤ v * 2 ^ 122 := by
      rw [hbv]; exact mul_le_mul_of_nonneg_left hB1le hv.le
    have e3 : v * 2 ^ 122 / 2 ^ 33 = v * 2 ^ 89 := by ring
    linarith
  have hlog : (l : ℝ) * Real.log 2 ≤ Real.log v + 89 * Real.log 2 := by
    have := Real.log_le_log (by positivity) h2l
    rw [Real.log_pow, Real.log_mul hv.ne' (by positivity), Real.log_pow] at this
    push_cast at this; linarith
  have hlv := Real.log_le_sub_one_of_pos hv
  have hl2 := Real.log_two_lt_d9
  show (((l + 101 : ℕ)) : ℝ) * Real.log 2 ≤ _
  push_cast
  rw [add_mul]
  linarith

/-- `√(m_J ln 2 ℓmax_J/μ) ≤ √B_1 (20 + 3 v)`. -/
theorem sqrt_mlam_le (J : ℕ) (hJ : 1 ≤ J) :
    √((((mkRow S0 r0).mT J : ℕ) : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu)) ≤
      √(rowBlocks S0 1 : ℝ) * (20 + 3 * ((rowBlocks S0 J : ℝ) / rowBlocks S0 1)) := by
  have hm := mT_log_le hR J hJ
  have hle := lam_le hR J
  have hge := lam_ge (S0 := S0) (r0 := r0) J
  have hBn : (100 * rowBlocks S0 (J + 1) : ℝ) ≤ 111 * rowBlocks S0 J + 99 := by
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have : 100 * rowBlocks S0 (i + 2) ≤ 111 * rowBlocks S0 (i + 1) + 99 := by
      show 100 * ((111 * rowBlocks S0 (i + 1) + 99) / 100) ≤ _; omega
    exact_mod_cast this
  have hb : (2 : ℝ) ^ 118 ≤ rowBlocks S0 J := by exact_mod_cast rowBlocks_ge hR J
  have hB1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  change (mkRow S0 r0).lmax J / mu ≤ (rowBlocks S0 (J + 1) : ℝ) + (rowBlocks S0 (J + 1) : ℝ) / 2 ^ 29
    at hle
  change (rowBlocks S0 (J + 1) : ℝ) ≤ (mkRow S0 r0).lmax J / mu at hge
  set lam := (mkRow S0 r0).lmax J / mu with hlam
  set m : ℝ := (((mkRow S0 r0).mT J : ℕ) : ℝ) with hmd
  set v : ℝ := (rowBlocks S0 J : ℝ) / rowBlocks S0 1 with hvd
  have hv : 0 < v := div_pos (lt_of_lt_of_le (by positivity) hb) hB1
  have hbv : (rowBlocks S0 J : ℝ) = v * rowBlocks S0 1 := by rw [hvd, div_mul_cancel₀ _ hB1.ne']
  have hlam1 : lam ≤ 1.1101 * (v * rowBlocks S0 1) := by rw [← hbv]; linarith
  have hlam0 : 0 ≤ lam := le_trans (Nat.cast_nonneg _) hge
  have hm0 : 0 ≤ m * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le
  have hX : m * Real.log 2 * lam ≤ (131.7 + v) * (1.1101 * (v * rowBlocks S0 1)) :=
    mul_le_mul hm hlam1 hlam0 (by linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hm0 hlam0), Real.sq_sqrt hB1.le]
  have hpoly : (131.7 + v) * (1.1101 * v) ≤ (20 + 3 * v) ^ 2 := by
    have h := sq_nonneg (v - 2)
    norm_num at h ⊢
    nlinarith
  have := mul_le_mul_of_nonneg_left hpoly hB1.le
  nlinarith

theorem rowClock : ∀ J, 1 ≤ J → ((mkRow S0 r0).dmaxF J : ℝ) - (mkRow S0 r0).S J / 2 +
    mu * (mkRow S0 r0).zeta J / L3 ≤
      2 ^ (-52 : ℤ) * ((mkRow S0 r0).S J - (mkRow S0 r0).dmaxF J * L3) := by
  intro J hJ
  have hL3 : 1 < L3 := one_lt_L3
  have hL := L3_lt
  have hmu := mu_lt
  -- the zeta term
  have hsq := sqrt_mlam_le hR J hJ
  have hm := mT_log_le hR J hJ
  have hz : (mkRow S0 r0).zeta J = (mu + (((mkRow S0 r0).mT J : ℕ) : ℝ) + L3 *
      √((((mkRow S0 r0).mT J : ℕ) : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu))) / mu := rfl
  set sq := √((((mkRow S0 r0).mT J : ℕ) : ℝ) * Real.log 2 * ((mkRow S0 r0).lmax J / mu)) with hsqd
  set m : ℝ := (((mkRow S0 r0).mT J : ℕ) : ℝ) with hmd
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hZ : mu * (mkRow S0 r0).zeta J / L3 ≤ mu + m + sq := by
    rw [hz, mul_div_cancel₀ _ mu_pos.ne', add_div, mul_div_cancel_left₀ _ (by linarith : L3 ≠ 0)]
    have : (mu + m) / L3 ≤ mu + m := div_le_self (by linarith [mu_pos]) hL3.le
    linarith
  have hl2 : 0.69 * m ≤ m * Real.log 2 := by
    have h := Real.log_two_gt_d9
    have := mul_le_mul_of_nonneg_left (show (0.69 : ℝ) ≤ Real.log 2 by linarith) hm0
    linarith


  -- the radius term
  have hRg := radSum_le_sqrt (r0 := r0) hR J hJ
  have hg := sqrt_g_le (r0 := r0) hR J hJ
  have hs1 := s1_ge (r0 := r0) hR
  have hr0 : (r0 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hR.2.2.2
  -- the source height
  have h1 : 2 * (mkRow S0 r0).dmaxF J ≤ (mkRow S0 r0).S J + 2 * radSum (mkRow S0 r0).r J :=
    two_mul_dmaxOf_le _ _ J
  have h1' : (2 * (mkRow S0 r0).dmaxF J : ℝ) ≤ (mkRow S0 r0).S J +
      2 * ((radSum (rowRadii S0 r0) J : ℕ) : ℝ) := by exact_mod_cast h1
  have hSb : S0 + rowBlocks S0 J ≤ (mkRow S0 r0).S J := by
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    show S0 + rowBlocks S0 (i + 1) ≤ sumUpTo (rowBlocks S0) (i + 1)
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
    have := S0_le_sum (S0 := S0) i
    omega
  have hSb' : (S0 : ℝ) + rowBlocks S0 J ≤ (mkRow S0 r0).S J := by exact_mod_cast hSb
  have hB1f := (B1_facts (r0 := r0) hR).2.2
  have hB1f' : (1000 * rowBlocks S0 1 : ℝ) ≤ 150 * S0 := by exact_mod_cast hB1f
  have hB1 : (0 : ℝ) < rowBlocks S0 1 := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (rowBlocks_one_ge hR)
  set s1 := √(rowBlocks S0 1 : ℝ) with hs1d
  set v : ℝ := (rowBlocks S0 J : ℝ) / rowBlocks S0 1 with hvd
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) hB1.le
  have hss : s1 * s1 = (rowBlocks S0 1 : ℝ) := Real.mul_self_sqrt hB1.le
  set w := s1 * v with hwd
  have hbw : (rowBlocks S0 J : ℝ) = s1 * w := by
    rw [hwd, ← mul_assoc, hss, hvd, mul_div_cancel₀ _ hB1.ne']
  have hs10 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := mul_nonneg hs10 hv
  have hvw : v ≤ w := by
    rw [hwd]; exact le_mul_of_one_le_left hv (le_trans (by norm_num) hs1)
  have hp1 : 193 * 2 ^ 52 * s1 ≤ s1 * s1 := mul_le_mul_of_nonneg_right hs1 hs10
  have hp2 : 193 * 2 ^ 52 * w ≤ s1 * w := mul_le_mul_of_nonneg_right hs1 hw0
  have hg' : 22 * √(gOf S0 J) ≤ 161 * s1 + 34 * w := by
    have : s1 * (161 + 34 * v) = 161 * s1 + 34 * w := by rw [hwd]; ring
    linarith
  have hsq' : sq ≤ 20 * s1 + 3 * w := by
    have : s1 * (20 + 3 * v) = 20 * s1 + 3 * w := by rw [hwd]; ring
    linarith
  set R : ℝ := ((radSum (rowRadii S0 r0) J : ℕ) : ℝ) with hRd
  set d : ℝ := ((mkRow S0 r0).dmaxF J : ℝ) with hdd
  set S : ℝ := ((mkRow S0 r0).S J : ℝ) with hSd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdL : d * L3 ≤ (S / 2 + R) * 1.585 := by
    have := mul_le_mul_of_nonneg_left hL.le hd0
    linarith
  have h52 : (2 : ℝ) ^ (-52 : ℤ) = 1 / 4503599627370496 := by norm_num
  rw [h52]
  rw [← hss] at hB1f'
  rw [hbw] at hSb'
  linarith

/-- `B_{J+1} ≤ 0.15 S_J`. -/
theorem blocks_ratio15 : ∀ J, 1000 * rowBlocks S0 (J + 1) ≤ 150 * sumUpTo (rowBlocks S0) J := by
  intro J
  induction J with
  | zero =>
    show 1000 * (150 * S0 / 1000) ≤ 150 * (∑ j ∈ range 1, rowBlocks S0 j)
    rw [sum_range_one]; show _ ≤ 150 * S0; omega
  | succ J ih =>
    have h25 : 25 ≤ rowBlocks S0 (J + 1) := le_trans (by norm_num) (rowBlocks_ge hR (J + 1))
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
    show 1000 * ((111 * rowBlocks S0 (J + 1) + 99) / 100) ≤ _
    omega

/-- (G2) in the weak form needed here: `k_{I+2} ≤ 1.4 k_{I+1}`. -/
theorem levels_ratio (I : ℕ) : 10 * rowLevels S0 r0 (I + 2) ≤ 14 * rowLevels S0 r0 (I + 1) := by
  have hfl1 := dmax_add_le_floor hR I
  have hfl2 := dmax_add_le_floor hR (I + 1)
  have hk1 : rowLevels S0 r0 (I + 1) = ⌊((sumUpTo (rowBlocks S0) I : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 1) := rfl
  have hk2 : rowLevels S0 r0 (I + 2) = ⌊((sumUpTo (rowBlocks S0) (I + 1) : ℝ) - 40) / L3⌋₊ -
      dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 2) := rfl
  set F1 := ⌊((sumUpTo (rowBlocks S0) I : ℝ) - 40) / L3⌋₊ with hF1d
  set F2 := ⌊((sumUpTo (rowBlocks S0) (I + 1) : ℝ) - 40) / L3⌋₊ with hF2d
  set D1 := dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 1) with hD1
  set D2 := dmaxOf (rowBlocks S0) (rowRadii S0 r0) (I + 2) with hD2
  rw [hk1, hk2]
  suffices h : (10 * ((F2 : ℝ) - D2)) ≤ 14 * ((F1 : ℝ) - D1) by
    have e1 : ((F1 - D1 : ℕ) : ℝ) = (F1 : ℝ) - D1 := Nat.cast_sub (by omega)
    have e2 : ((F2 - D2 : ℕ) : ℝ) = (F2 : ℝ) - D2 := Nat.cast_sub (by omega)
    have : ((10 * (F2 - D2) : ℕ) : ℝ) ≤ ((14 * (F1 - D1) : ℕ) : ℝ) := by
      push_cast [e1, e2]; linarith
    exact_mod_cast this
  have hS1 : sumUpTo (rowBlocks S0) (I + 1) = sumUpTo (rowBlocks S0) I + rowBlocks S0 (I + 1) := by
    rw [sumUpTo, sum_range_succ, ← sumUpTo]
  have hS2 : sumUpTo (rowBlocks S0) (I + 2) =
      sumUpTo (rowBlocks S0) I + rowBlocks S0 (I + 1) + rowBlocks S0 (I + 2) := by
    rw [sumUpTo, sum_range_succ, ← sumUpTo, hS1]
  have hd1 := two_mul_dmaxOf_le (rowBlocks S0) (rowRadii S0 r0) (I + 1)
  have hd2 := sum_le_two_dmax (rowBlocks S0) (rowRadii S0 r0) (I + 2)
  rw [hS1] at hd1
  rw [hS2] at hd2
  have hJ : (I + 2 + 1) * 2 ^ 118 ≤ sumUpTo (rowBlocks S0) (I + 2) := by
    have := Finset.card_nsmul_le_sum (range (I + 2 + 1)) (rowBlocks S0) (2 ^ 118)
      (fun j _ => rowBlocks_ge hR j)
    rwa [card_range, smul_eq_mul] at this
  rw [hS2] at hJ
  have hBn : 111 * rowBlocks S0 (I + 1) ≤ 100 * rowBlocks S0 (I + 2) := by
    show _ ≤ 100 * ((111 * rowBlocks S0 (I + 1) + 99) / 100); omega
  have h15 := blocks_ratio15 hR I
  have hR1 := radSum_succ_le hR I
  have hS40 : 40 ≤ sumUpTo (rowBlocks S0) I :=
    le_trans (le_trans (by norm_num) hR.1) (S0_le_sum I)
  set s := sumUpTo (rowBlocks S0) I with hs
  set b := rowBlocks S0 (I + 1) with hb
  set b' := rowBlocks S0 (I + 2) with hb'
  set R1 := radSum (rowRadii S0 r0) (I + 1) with hR1d
  have hL := L3_lt
  have hL' := L3_gt
  have hL3 : 0 < L3 := by linarith
  have hs40 : (40 : ℝ) ≤ s := by exact_mod_cast hS40
  have hF1 : ((s : ℝ) - 40) / L3 < F1 + 1 := Nat.lt_floor_add_one _
  have hF2 : (F2 : ℝ) ≤ ((s : ℝ) + b - 40) / L3 := by
    have := Nat.floor_le (show (0 : ℝ) ≤ (((s + b : ℕ) : ℝ) - 40) / L3 by
      apply div_nonneg _ hL3.le; push_cast; have : (0 : ℝ) ≤ b := Nat.cast_nonneg _; linarith)
    rw [hF2d, hS1]; push_cast at this ⊢; exact this
  have hF1' : 0.6309 * ((s : ℝ) - 40) ≤ ((s : ℝ) - 40) / L3 := by
    rw [le_div_iff₀ hL3]; nlinarith
  have hF2' : ((s : ℝ) + b - 40) / L3 ≤ 0.6314 * ((s : ℝ) + b - 40) := by
    have : (0 : ℝ) ≤ (s : ℝ) + b - 40 := by have : (0 : ℝ) ≤ b := Nat.cast_nonneg _; linarith
    rw [div_le_iff₀ hL3]; nlinarith
  have hd1' : (2 * D1 : ℝ) ≤ s + b + 2 * R1 := by exact_mod_cast hd1
  have hd2' : ((s : ℝ) + b + b') ≤ 2 * D2 + (I + 2 + 1) := by exact_mod_cast hd2
  have hJ' : ((I + 2 + 1) * 2 ^ 118 : ℝ) ≤ s + b + b' := by exact_mod_cast hJ
  have hBn' : (111 * b : ℝ) ≤ 100 * b' := by exact_mod_cast hBn
  have h15' : (1000 * b : ℝ) ≤ 150 * s := by exact_mod_cast h15
  have hb0 : (2 : ℝ) ^ 118 ≤ b := by exact_mod_cast rowBlocks_ge hR (I + 1)
  linarith

theorem rowRadii_pos : ∀ j, 1 ≤ rowRadii S0 r0 j
  | 0 => by
    show 1 ≤ r0
    have h := hR.2.2.1
    have : 1 ≤ S0 := le_trans Nat.one_le_two_pow hR.1
    rcases Nat.eq_zero_or_pos r0 with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  | j + 1 => by
    show 1 ≤ Nat.sqrt _ + 2
    omega

theorem W_mono (J : ℕ) : (mkRow S0 r0).W J ≤ (mkRow S0 r0).W (J + 1) := by
  have h1 := dminOf_le_dmaxOf (rowBlocks S0) (rowRadii S0 r0) (rowRadii_pos hR) J
  have h2 := dminOf_le_dmaxOf (rowBlocks S0) (rowRadii S0 r0) (rowRadii_pos hR) (J + 1)
  have hr := rowRadii_pos hR (J + 1)
  have hw : winLo (rowBlocks S0 (J + 1)) (rowRadii S0 r0 (J + 1)) ≤
      winHi (rowBlocks S0 (J + 1)) (rowRadii S0 r0 (J + 1)) := by unfold winLo winHi; omega

  show dmaxOf (rowBlocks S0) (rowRadii S0 r0) J - dminOf (rowBlocks S0) (rowRadii S0 r0) J + 1 ≤
    dmaxOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) - dminOf (rowBlocks S0) (rowRadii S0 r0) (J + 1) + 1
  simp only [dmaxOf, dminOf, sum_range_succ (n := J + 1)] at h2 ⊢
  simp only [dmaxOf, dminOf] at h1
  omega

/-- `T_J ≤ E_J + E_{J+1} + (3/4 + 2^-39) 2^-98`. -/
theorem Tm_le (J : ℕ) (hJ : 1 ≤ J) : (mkRow S0 r0).Tm J ≤
    (mkRow S0 r0).E J + (mkRow S0 r0).E (J + 1) + (3 / 4 + 2 ^ (-39 : ℤ)) * 2 ^ (-98 : ℤ) := by
  obtain ⟨I, rfl⟩ : ∃ I, J = I + 1 := ⟨J - 1, by omega⟩
  have hrat := levels_ratio hR I
  have hg := mkRow_gate hR (I + 2)
  have hg1 := mkRow_gate hR (I + 1)
  have hg2 := mkRow_gate hR (I + 1 + 2)
  have hk : ((mkRow S0 r0).k (I + 1 + 1) : ℝ) ≤ 1.4 * ((mkRow S0 r0).k (I + 1) : ℝ) := by
    have : (10 * (mkRow S0 r0).k (I + 2) : ℝ) ≤ 14 * (mkRow S0 r0).k (I + 1) := by exact_mod_cast hrat
    linarith
  have hgR : (mxGateLevel : ℝ) ≤ (mkRow S0 r0).k (I + 1 + 1) := by exact_mod_cast hg
  have hgR1 : (mxGateLevel : ℝ) ≤ (mkRow S0 r0).k (I + 1) := by exact_mod_cast hg1
  have hgR2 : (mxGateLevel : ℝ) ≤ (mkRow S0 r0).k (I + 1 + 2) := by exact_mod_cast hg2
  have hgate1 : (1 : ℝ) ≤ mxGateLevel := by rw [mxGateLevel_def]; norm_num
  have hhalf := mx_half hgR hk
  have hM1 := mxProfile_nonneg .b (le_trans hgate1 hgR)
  have hM2 := mxProfile_nonneg .b (le_trans hgate1 hgR2)
  have hW := W_mono (r0 := r0) hR (I + 1)
  have hW' : ((mkRow S0 r0).W (I + 1) : ℝ) ≤ (mkRow S0 r0).W (I + 1 + 1) := by exact_mod_cast hW
  have hW0 : (0 : ℝ) ≤ (mkRow S0 r0).W (I + 1) := Nat.cast_nonneg _
  have he1 := Real.exp_nonneg (-2 * ((mkRow S0 r0).r (I + 1 + 1) : ℝ) ^ 2 / (mkRow S0 r0).B (I + 1 + 1))
  have he2 := Real.exp_nonneg (-2 * ((mkRow S0 r0).r (I + 1 + 1 + 1) : ℝ) ^ 2 /
    (mkRow S0 r0).B (I + 1 + 1 + 1))
  have hF : (0 : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  simp only [Sched.E, Sched.Tm]
  set F := (3 / 4 + 2 ^ (-39 : ℤ) : ℝ)
  set W1 := ((mkRow S0 r0).W (I + 1) : ℝ)
  set W2 := ((mkRow S0 r0).W (I + 1 + 1) : ℝ)
  set M1 := mxProfile .b ((mkRow S0 r0).k (I + 1))
  set M2 := mxProfile .b ((mkRow S0 r0).k (I + 1 + 1))
  set M3 := mxProfile .b ((mkRow S0 r0).k (I + 1 + 1 + 1))
  have hM3 : 0 ≤ M3 := mxProfile_nonneg .b (le_trans hgate1 hgR2)
  have k1 : W1 * M2 ≤ W2 * M2 := mul_le_mul_of_nonneg_right hW' hM1
  have k2 : 2 * W1 * M1 ≤ W1 * (M1 + M2) + W1 * M2 := by nlinarith
  have k3 : 0 ≤ W1 * (2 * Real.exp (-2 * ((mkRow S0 r0).r (I + 1 + 1) : ℝ) ^ 2 /
      (mkRow S0 r0).B (I + 1 + 1))) := by positivity
  have k4 : 0 ≤ W2 * (M3 + 2 * Real.exp (-2 * ((mkRow S0 r0).r (I + 1 + 1 + 1) : ℝ) ^ 2 /
      (mkRow S0 r0).B (I + 1 + 1 + 1))) := by
    have : (0 : ℝ) ≤ W2 := le_trans hW0 hW'
    positivity
  have key : 2 * W1 * M1 ≤ W1 * (M1 + M2 + 2 * Real.exp (-2 * ((mkRow S0 r0).r (I + 1 + 1) : ℝ) ^ 2 /
      (mkRow S0 r0).B (I + 1 + 1))) + W2 * (M2 + M3 + 2 * Real.exp (-2 *
      ((mkRow S0 r0).r (I + 1 + 1 + 1) : ℝ) ^ 2 / (mkRow S0 r0).B (I + 1 + 1 + 1))) := by
    nlinarith
  have := mul_le_mul_of_nonneg_left key hF
  nlinarith

/-- The budget field of `Good` from a bound on all partial sums of the propagation errors. -/
theorem budget_of_sum (hsum : ∀ N, ∑ j ∈ range N, (mkRow S0 r0).E j ≤
    8763 / 10000 - 2 ^ (-10 : ℤ) - 2 ^ (-98 : ℤ)) :
    ∀ J, 1 ≤ J → ∑ j ∈ range J, (mkRow S0 r0).E j + (mkRow S0 r0).Tm J + 2 ^ (-10 : ℤ) ≤
      8763 / 10000 := by
  intro J hJ
  have hT := Tm_le hR J hJ
  have hs := hsum (J + 2)
  rw [sum_range_succ, sum_range_succ] at hs
  have h98 : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) * 2 ^ (-98 : ℤ) ≤ 2 ^ (-98 : ℤ) := by
    have : (3 / 4 + 2 ^ (-39 : ℤ) : ℝ) ≤ 1 := by norm_num
    have h0 : (0 : ℝ) ≤ 2 ^ (-98 : ℤ) := by positivity
    nlinarith
  linarith

theorem mkRow_clock : ∀ J, 1 ≤ J → ((mkRow S0 r0).dmaxF J : ℝ) - (mkRow S0 r0).S J / 2 +
    mu * (mkRow S0 r0).zeta J / L3 ≤
      2 ^ (-52 : ℤ) * ((mkRow S0 r0).S J - (mkRow S0 r0).dmaxF J * L3) := rowClock hR

/-- `Good` from the range and the budget. -/
theorem mkRow_good (hbud : ∀ J, 1 ≤ J → ∑ j ∈ range J, (mkRow S0 r0).E j + (mkRow S0 r0).Tm J +
    2 ^ (-10 : ℤ) ≤ 8763 / 10000) : (mkRow S0 r0).Good where
  B_pos := mkRow_B_pos hR
  rad := mkRow_rad hR
  gate := mkRow_gate hR
  k_le := mkRow_k_le hR
  pack := mkRow_pack hR
  offTail := mkRow_offTail hR
  r0_sq := mkRow_r0_sq hR
  dmin0 := mkRow_dmin0 hR
  lmax_ge := mkRow_lmax_ge hR
  zeta_le := mkRow_zeta_le hR
  hoeff := mkRow_hoeff hR
  mT_ge := mkRow_mT_ge hR
  dT_ge := mkRow_dT_ge hR
  tpack := mkRow_tpack hR
  toff := mkRow_toff hR
  overlap := mkRow_overlap hR
  grow := mkRow_grow hR
  clock := mkRow_clock hR
  budget := hbud

/-- `aR 1 ≤ S_1 + 1 ≤ 2^352 + 1` (crude; only `c ≥ aR 1 - 1` is used). -/
theorem mkRow_aR_one_le : (mkRow S0 r0).aR 1 ≤ 2 ^ 352 + 1 := by
  have hL3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hS : (mkRow S0 r0).S 1 ≤ 2 ^ 352 := by
    simp only [Sched.S, sumUpTo, mkRow, sum_range_succ, range_zero, sum_empty, rowBlocks]
    have h1 := hR.2.1
    have h2 : 150 * S0 / 1000 ≤ S0 := by omega
    calc 0 + S0 + 150 * S0 / 1000 ≤ 2 ^ 124 + 2 ^ 124 := by omega
      _ ≤ 2 ^ 352 := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hS' : ((mkRow S0 r0).S 1 : ℝ) ≤ 2 ^ 352 := by exact_mod_cast hS
  have hd : (0 : ℝ) ≤ (mkRow S0 r0).dminF 1 * L3 := by positivity
  simp only [Sched.aR]
  linarith

end Range

/-! ## Row A (`K = 117`) and row B (`K = 116`) -/

/-- `S_0` of row A. -/
def rowA_S0 : ℕ := 2 ^ 123
/-- `r_0 = ⌈√(8 S_0)⌉ = 2^63` of row A. -/
def rowA_r0 : ℕ := 2 ^ 63
/-- `S_0` of row B. -/
def rowB_S0 : ℕ := 11 * 2 ^ 119
/-- `r_0 = ⌈√(8 S_0)⌉` of row B. -/
def rowB_r0 : ℕ := 7647616087025832027

/-- Row A. -/
noncomputable def rowA : Sched := mkRow rowA_S0 rowA_r0
/-- Row B. -/
noncomputable def rowB : Sched := mkRow rowB_S0 rowB_r0

theorem rowA_range : RowRange rowA_S0 rowA_r0 := by
  unfold RowRange rowA_S0 rowA_r0
  norm_num

theorem rowB_range : RowRange rowB_S0 rowB_r0 := by
  unfold RowRange rowB_S0 rowB_r0
  norm_num

/-- The conductor of row A. -/
theorem rowA_q : rowA.q = 5795434061622233215083970819677078159 := by
  simp only [rowA, mkRow, Sched.q, Sched.dmaxB, winHi, rowBlocks, rowRadii, rowLevels, rowA_S0,
    rowA_r0]
  norm_num

/-- The conductor of row B. -/
theorem rowB_q : rowB.q = 3984360917365285336676777750216164893 := by
  simp only [rowB, mkRow, Sched.q, Sched.dmaxB, winHi, rowBlocks, rowRadii, rowLevels, rowB_S0,
    rowB_r0]
  norm_num

end CollatzPosDens.Level.FixedTime
