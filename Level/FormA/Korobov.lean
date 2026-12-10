module

public import Level.FormA.Main
public import Level.Param
public import CollatzPosDens.Recipe.PhQstarValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Form A at Korobov height, conditional on Korobov 1972 Theorem 4

* `KorobovThm4Base2`: Korobov's Theorem 4 (1972, p. 666) for base `2` and `p = 3` (`β = 1`),
  stated as a hypothesis. It is never assumed as an axiom.
* `sum_full_period`: a window of `2·3^(n+1)` consecutive exponents (a full period of `2` mod
  `3^(n+2)`) has character sum `0`.
* `korobov_window`: Theorem 4 for a window with arbitrary start.
* `windowBound_korDelta`: the uniform block bound `δ = 3 exp(-γ (log L)^3 / (T log 3)^2)` for
  `L = 2·3^ℓ` at every conductor `2 ≤ t ≤ T`. Three ranges:
  - `t ≤ ℓ + 1`: `L` is a multiple of the period, the sum is `0`;
  - `ℓ + 2 ≤ t ≤ 2ℓ + 1`: split the window into `2·3^(ℓ-p)` windows of length `3^p`,
    `p = ⌊t/2⌋`, and apply Theorem 4 to each (`r = t/p ∈ (3/2, t/8)`);
  - `t ≥ 2ℓ + 2`: Theorem 4 on the whole window, monotone in `t`.
  This avoids Korobov's Lemma 2 (a completion bound) for
  the middle range, so the result depends on Theorem 4 alone.
* `korobov_crit`: the product criterion `(3δ)^(s-2) < L / (6·3^q)` from integer inequalities.
* `formA_korobov`, `density_of_korobov`: Form A at height `2^(2^118 - 2)` and the challenge
  count with density `1 / 2^2^2^118`, both from `KorobovThm4Base2` only.

The parameters are `ℓ = 2^117`, `L = 2·3^ℓ`, `s = 2^161`, `T = q* + s`. Every lemma is stated for
variable `ℓ, s, T, q`; the tower powers `3^(2^117)` and `2^(2^118 - 2)` are only compared in
`korobov_height`, through a lemma in a variable `y = 2^113`.
-/

@[expose] public section

open Finset Real

namespace CollatzPosDens.Level.DesignP

/-! ## The hypothesis -/

/-- Korobov's constant `γ = 1 / (3·10^6)` in Theorem 4. -/
noncomputable def korobovGamma : ℝ := 1 / (3 * 10 ^ 6)

theorem korobovGamma_pos : 0 < korobovGamma := by
  unfold korobovGamma
  positivity

/-- **Korobov 1972, Theorem 4** (p. 666), base `q = 2`, prime `p = 3`. Here `τ₀ = ord_3 2 = 2`,
`μ = 0` and `2^((μ+1)τ₀) - 1 = 3`, so `β = 1`: for `(a, 3) = 1`, `α > 12`, `P^r = 3^α` and
`3/2 < r < α/8`, `|∑_{x=0}^{P-1} e^{2πi a 2^x / 3^α}| < 3 P^(1 - γ/r^2)`.
The condition `2 ≤ P` only weakens the statement (it makes `log P > 0`). -/
def KorobovThm4Base2 : Prop :=
  ∀ (α P : ℕ) (a : ℤ), ¬ (3 : ℤ) ∣ a → 12 < α → 2 ≤ P →
    let r : ℝ := α * Real.log 3 / Real.log P
    3 / 2 < r → r < (α : ℝ) / 8 →
    ‖∑ x ∈ Finset.range P, e3 α (a * 2 ^ x)‖ < 3 * (P : ℝ) ^ (1 - korobovGamma / r ^ 2)

/-! ## Window algebra -/

theorem not_three_dvd_mul_two_pow {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (n : ℕ) :
    ¬ (3 : ℤ) ∣ a * 2 ^ n := by
  intro h
  rcases Int.prime_three.dvd_or_dvd h with h | h
  · exact ha h
  · have := Int.prime_three.dvd_of_dvd_pow h
    norm_num at this

/-- Window start absorption: `a 2^(x₀ + x) = (a 2^x₀) 2^x`. -/
theorem sum_Ico_e3_eq_range (t x₀ n : ℕ) (a : ℤ) :
    ∑ x ∈ Ico x₀ (x₀ + n), e3 t (a * 2 ^ x) = ∑ x ∈ range n, e3 t (a * 2 ^ x₀ * 2 ^ x) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun x _ => ?_
  rw [pow_add, mul_assoc]

/-- A window of length `J * P` is `J` consecutive windows of length `P`. -/
theorem sum_Ico_mul_eq (f : ℕ → ℂ) (x₀ P J : ℕ) :
    ∑ x ∈ Ico x₀ (x₀ + J * P), f x =
      ∑ j ∈ range J, ∑ x ∈ Ico (x₀ + j * P) (x₀ + j * P + P), f x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show x₀ + (J + 1) * P = x₀ + J * P + P by ring,
      ← sum_Ico_consecutive f (Nat.le_add_right x₀ (J * P)) (Nat.le_add_right _ P), ih,
      sum_range_succ]

/-- A bound `B` on all windows of length `P` gives `J B` on all windows of length `J P`. -/
theorem norm_window_mul_le {t P J : ℕ} {B : ℝ}
    (h : ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → ∀ x₀ : ℕ, ‖∑ x ∈ Ico x₀ (x₀ + P), e3 t (a * 2 ^ x)‖ ≤ B)
    {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (x₀ : ℕ) :
    ‖∑ x ∈ Ico x₀ (x₀ + J * P), e3 t (a * 2 ^ x)‖ ≤ J * B := by
  rw [sum_Ico_mul_eq]
  calc _ ≤ ∑ j ∈ range J, ‖∑ x ∈ Ico (x₀ + j * P) (x₀ + j * P + P), e3 t (a * 2 ^ x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ range J, B := sum_le_sum fun j _ => h a ha _
    _ = J * B := by rw [sum_const, card_range, nsmul_eq_mul]

/-! ## Full periods cancel -/

/-- `e3 t` has period `3^t`. -/
theorem e3_add_pow_mul (t : ℕ) (z w : ℤ) : e3 t (z + 3 ^ t * w) = e3 t z := by
  have h0 : ((3 ^ t * w : ℤ) : ZMod (3 ^ t)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ t)).2 (by push_cast; exact dvd_mul_right _ _)
  rw [e3_add]
  have h1 : e3 t (3 ^ t * w) = 1 := by
    rw [e3, h0, AddChar.map_zero_eq_one]
  rw [h1, mul_one]

/-- `3^(n+1) ∣ 2^(2·3^n) - 1`. -/
theorem three_pow_dvd_two_pow_sub_one (n : ℕ) : (3 : ℤ) ^ (n + 1) ∣ 2 ^ (2 * 3 ^ n) - 1 := by
  have hord : orderOf (4 : ZMod (3 ^ (n + 1))) = 3 ^ n := by
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) n
    rwa [show (1 + ((3 : ℕ) : ZMod (3 ^ (n + 1)))) = 4 by norm_num] at this
  have h4 : (2 : ZMod (3 ^ (n + 1))) ^ (2 * 3 ^ n) = 1 := by
    have h := pow_orderOf_eq_one (4 : ZMod (3 ^ (n + 1)))
    rw [hord] at h
    rw [pow_mul, show (2 : ZMod (3 ^ (n + 1))) ^ 2 = 4 by norm_num, h]
  have h0 : ((2 ^ (2 * 3 ^ n) - 1 : ℤ) : ZMod (3 ^ (n + 1))) = 0 := by
    push_cast
    rw [h4, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (n + 1))).1 h0
  exact_mod_cast this

/-- `3^(n+2) ∤ 2^(2·3^n) - 1`. -/
theorem not_three_pow_dvd_two_pow_sub_one (n : ℕ) : ¬ (3 : ℤ) ^ (n + 2) ∣ 2 ^ (2 * 3 ^ n) - 1 := by
  intro h
  have h0 : ((2 ^ (2 * 3 ^ n) - 1 : ℤ) : ZMod (3 ^ (n + 1 + 1))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast h)
  push_cast at h0
  have h3 : 0 < 3 ^ n := by positivity
  exact two_pow_ne_one (n := n + 1) (d := 2 * 3 ^ n) (by omega) (by rw [pow_succ]; omega)
    (sub_eq_zero.1 h0)

/-- **Full periods cancel** (O4): `∑_{x ∈ [x₀, x₀ + 2·3^(n+1))} e3 (n+2) (a 2^x) = 0` for a
unit `a`. Split the period into three blocks of length `2·3^n`; since
`2^(2·3^n) = 1 + 3^(n+1) w` with `3 ∤ w`, the three terms with the same position are
`e3 (n+2) z · (1 + ω + ω²)` with `ω` a primitive cube root of unity. -/
theorem sum_full_period (n : ℕ) {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (x₀ : ℕ) :
    ∑ x ∈ Ico x₀ (x₀ + 3 * (2 * 3 ^ n)), e3 (n + 2) (a * 2 ^ x) = 0 := by
  obtain ⟨w, hw⟩ := three_pow_dvd_two_pow_sub_one n
  have hw3 : ¬ (3 : ℤ) ∣ w := by
    rintro ⟨v, rfl⟩
    exact not_three_pow_dvd_two_pow_sub_one n ⟨v, by rw [hw]; ring⟩
  have h2 : (2 : ℤ) ^ (2 * 3 ^ n) = 1 + 3 ^ (n + 1) * w := by linear_combination hw
  have key : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
      ∑ j ∈ range 3, e3 (n + 2) (z * (2 ^ (2 * 3 ^ n)) ^ j) = 0 := by
    intro z hz
    have hzw : ¬ (3 : ℤ) ∣ z * w := fun h => (Int.prime_three.dvd_or_dvd h).elim hz hw3
    have hsplit : ∀ u : ℤ, e3 (n + 2) (z + 3 ^ (n + 1) * u) = e3 (n + 2) z * e3 1 u := by
      intro u
      rw [e3_add, e3_pow_mul (show n + 2 = 1 + (n + 1) by omega)]
    have horth : e3 1 (0 * (z * w)) + e3 1 (1 * (z * w)) + e3 1 (2 * (z * w)) = 0 := by
      have h := sum_range_e3_mul 1 (z * w)
      have hc : ¬ (3 : ℤ) ^ 1 ∣ z * w := by rwa [pow_one]
      simp only [hc, ite_false] at h
      simpa [sum_range_succ] using h
    rw [h2]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [show z * (1 + 3 ^ (n + 1) * w) ^ 0 = z + 3 ^ (n + 1) * (0 * (z * w)) by ring,
      show z * (1 + 3 ^ (n + 1) * w) ^ 1 = z + 3 ^ (n + 1) * (1 * (z * w)) by ring,
      show z * (1 + 3 ^ (n + 1) * w) ^ 2 =
        z + 3 ^ (n + 1) * (2 * (z * w)) + 3 ^ (n + 2) * (3 ^ n * z * w ^ 2) by ring,
      e3_add_pow_mul, hsplit, hsplit, hsplit]
    linear_combination e3 (n + 2) z * horth
  rw [sum_Ico_mul_eq]
  have hin : ∀ j ∈ range 3,
      ∑ x ∈ Ico (x₀ + j * (2 * 3 ^ n)) (x₀ + j * (2 * 3 ^ n) + 2 * 3 ^ n),
          e3 (n + 2) (a * 2 ^ x) =
        ∑ i ∈ range (2 * 3 ^ n), e3 (n + 2) (a * 2 ^ (x₀ + i) * (2 ^ (2 * 3 ^ n)) ^ j) := by
    intro j _
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [← pow_mul, mul_assoc, ← pow_add,
      show x₀ + j * (2 * 3 ^ n) + i = x₀ + i + 2 * 3 ^ n * j by ring]
  rw [sum_congr rfl hin, sum_comm]
  exact sum_eq_zero fun i _ => key _ (not_three_dvd_mul_two_pow ha _)

/-! ## Theorem 4 for one window -/

/-- **Theorem 4 for a window with arbitrary start**, in exponential form:
`P^(1 - γ/r^2) = P exp(-γ (log P)^3 / (t log 3)^2)` for `r = t log 3 / log P`. -/
theorem korobov_window (hK : KorobovThm4Base2) {t P : ℕ} (ht : 12 < t) (hP : 2 ≤ P)
    (h1 : 3 / 2 * Real.log P < t * Real.log 3) (h2 : 8 * Real.log 3 < Real.log P)
    {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (x₀ : ℕ) :
    ‖∑ x ∈ Ico x₀ (x₀ + P), e3 t (a * 2 ^ x)‖ ≤
      3 * P * Real.exp (-(korobovGamma * Real.log P ^ 3 / (t * Real.log 3) ^ 2)) := by
  rw [sum_Ico_e3_eq_range]
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlP : 0 < Real.log P := by linarith
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hr1 : 3 / 2 < (t : ℝ) * Real.log 3 / Real.log P := by
    rw [lt_div_iff₀ hlP]
    exact h1
  have hr2 : (t : ℝ) * Real.log 3 / Real.log P < t / 8 := by
    rw [div_lt_div_iff₀ hlP (by norm_num)]
    have := mul_lt_mul_of_pos_left h2 ht0
    linarith
  have hk : ‖∑ x ∈ range P, e3 t (a * 2 ^ x₀ * 2 ^ x)‖ <
      3 * (P : ℝ) ^ (1 - korobovGamma / ((t : ℝ) * Real.log 3 / Real.log P) ^ 2) :=
    hK t P (a * 2 ^ x₀) (not_three_dvd_mul_two_pow ha x₀) ht hP hr1 hr2
  refine le_of_lt (lt_of_lt_of_eq hk ?_)
  have hl3' := hl3.ne'
  have hlP' := hlP.ne'
  have ht0' := ht0.ne'
  have hexp : Real.log P * (1 - korobovGamma / ((t : ℝ) * Real.log 3 / Real.log P) ^ 2) =
      Real.log P + -(korobovGamma * Real.log P ^ 3 / (t * Real.log 3) ^ 2) := by
    field_simp
    ring
  rw [Real.rpow_def_of_pos hPpos, hexp, Real.exp_add, Real.exp_log hPpos]
  ring

/-- **Window-bound form of Theorem 4**. -/
theorem windowBound_korobov (hK : KorobovThm4Base2) {t L : ℕ} (ht : 12 < t) (hL : 2 ≤ L)
    (h1 : 3 / 2 * Real.log L < t * Real.log 3) (h2 : 8 * Real.log 3 < Real.log L) :
    WindowBound t L (3 * Real.exp (-(korobovGamma * Real.log L ^ 3 / (t * Real.log 3) ^ 2))) := by
  intro a ha x₀
  refine (korobov_window hK ht hL h1 h2 ha x₀).trans (le_of_eq ?_)
  ring

/-! ## The uniform block bound -/

/-- Korobov's block bound for window length `L` and conductor reach `T`:
`δ = 3 exp(-γ (log L)^3 / (T log 3)^2)`. -/
noncomputable def korDelta (L T : ℕ) : ℝ :=
  3 * Real.exp (-(korobovGamma * Real.log L ^ 3 / (T * Real.log 3) ^ 2))

theorem korDelta_nonneg (L T : ℕ) : 0 ≤ korDelta L T := by
  unfold korDelta
  positivity

theorem log_window_ge (ℓ : ℕ) : (ℓ : ℝ) * Real.log 3 ≤ Real.log ((2 * 3 ^ ℓ : ℕ) : ℝ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  push_cast
  linarith [pow_pos (show (0 : ℝ) < 3 by norm_num) ℓ]

theorem log_window_le (ℓ : ℕ) : Real.log ((2 * 3 ^ ℓ : ℕ) : ℝ) ≤ ((ℓ : ℝ) + 1) * Real.log 3 := by
  have h : ((ℓ : ℝ) + 1) = ((ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [pow_succ]
  linarith [pow_pos (show (0 : ℝ) < 3 by norm_num) ℓ]

/-- The integer inequality behind the middle range: `(ℓ+1)^3 t^2 ≤ p^3 T^2` for
`p = ⌊t/2⌋`, `ℓ + 2 ≤ t` and `18 (ℓ+1)^2 ≤ T^2`. -/
theorem mid_range_nat {ℓ T t : ℕ} (hT : 18 * (ℓ + 1) ^ 2 ≤ T ^ 2) (h1 : ℓ + 2 ≤ t) :
    (ℓ + 1) ^ 3 * t ^ 2 ≤ (t / 2) ^ 3 * T ^ 2 := by
  have ht3 : t ≤ 3 * (t / 2) := by omega
  have hl2 : ℓ + 1 ≤ 2 * (t / 2) := by omega
  calc (ℓ + 1) ^ 3 * t ^ 2 ≤ (ℓ + 1) ^ 3 * (3 * (t / 2)) ^ 2 := by gcongr
    _ = 9 * ((ℓ + 1) ^ 2 * ((ℓ + 1) * (t / 2) ^ 2)) := by ring
    _ ≤ 9 * ((ℓ + 1) ^ 2 * ((2 * (t / 2)) * (t / 2) ^ 2)) := by gcongr
    _ = 18 * (ℓ + 1) ^ 2 * (t / 2) ^ 3 := by ring
    _ ≤ T ^ 2 * (t / 2) ^ 3 := by gcongr
    _ = (t / 2) ^ 3 * T ^ 2 := by ring

/-- **Uniform block bound.** For `L = 2·3^ℓ`, `ℓ ≥ 20`, `18 (ℓ+1)^2 ≤ T^2` and every conductor
`2 ≤ t ≤ T`: `WindowBound t L (korDelta L T)`, from Theorem 4 only. -/
theorem windowBound_korDelta (hK : KorobovThm4Base2) {ℓ T t : ℕ} (hℓ : 20 ≤ ℓ)
    (hT : 18 * (ℓ + 1) ^ 2 ≤ T ^ 2) (ht : 2 ≤ t) (htT : t ≤ T) :
    WindowBound t (2 * 3 ^ ℓ) (korDelta (2 * 3 ^ ℓ) T) := by
  intro a ha x₀
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hγ := korobovGamma_pos
  set X := Real.log ((2 * 3 ^ ℓ : ℕ) : ℝ) with hXdef
  have hXlo : (ℓ : ℝ) * Real.log 3 ≤ X := log_window_ge ℓ
  have hXhi : X ≤ ((ℓ : ℝ) + 1) * Real.log 3 := log_window_le ℓ
  have hX0 : 0 ≤ X := le_trans (by positivity) hXlo
  have hδ : korDelta (2 * 3 ^ ℓ) T =
      3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) := rfl
  have hTl : (0 : ℝ) < T * Real.log 3 := mul_pos (by exact_mod_cast (by omega : 0 < T)) hl3
  have htl : (0 : ℝ) < t * Real.log 3 := mul_pos (by exact_mod_cast (by omega : 0 < t)) hl3
  rcases le_or_gt t (ℓ + 1) with h1 | h1
  · -- `t ≤ ℓ + 1`: whole periods
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    have hL : 2 * 3 ^ ℓ = 3 ^ (ℓ - 1 - n) * (3 * (2 * 3 ^ n)) := by
      conv_lhs => rw [show ℓ = (ℓ - 1 - n) + 1 + n by omega]
      ring
    have h0 := norm_window_mul_le (t := n + 2) (P := 3 * (2 * 3 ^ n)) (J := 3 ^ (ℓ - 1 - n))
      (B := 0) (fun a ha x₀ => by rw [sum_full_period n ha x₀, norm_zero]) ha x₀
    rw [← hL, mul_zero] at h0
    exact h0.trans (mul_nonneg (korDelta_nonneg _ _) (Nat.cast_nonneg _))
  rcases le_or_gt t (2 * ℓ + 1) with h2 | h2
  · -- `ℓ + 2 ≤ t ≤ 2ℓ + 1`: windows of length `3^p`, `p = ⌊t/2⌋`
    have hp9 : 9 ≤ t / 2 := by omega
    have hpℓ : t / 2 ≤ ℓ := by omega
    have hL : 2 * 3 ^ ℓ = (2 * 3 ^ (ℓ - t / 2)) * 3 ^ (t / 2) := by
      conv_lhs => rw [show ℓ = (ℓ - t / 2) + t / 2 by omega]
      ring
    have hlogP : Real.log ((3 ^ (t / 2) : ℕ) : ℝ) = ((t / 2 : ℕ) : ℝ) * Real.log 3 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    have hp9' : (9 : ℝ) ≤ ((t / 2 : ℕ) : ℝ) := by exact_mod_cast hp9
    have h3p : (3 : ℝ) * ((t / 2 : ℕ) : ℝ) < 2 * t := by
      exact_mod_cast (by omega : 3 * (t / 2) < 2 * t)
    have hP2 : 2 ≤ 3 ^ (t / 2) :=
      le_trans (by norm_num) (Nat.le_self_pow (by omega : t / 2 ≠ 0) 3)
    have hc1 : 3 / 2 * Real.log ((3 ^ (t / 2) : ℕ) : ℝ) < t * Real.log 3 := by
      rw [hlogP]
      nlinarith
    have hc2 : 8 * Real.log 3 < Real.log ((3 ^ (t / 2) : ℕ) : ℝ) := by
      rw [hlogP]
      nlinarith
    have hJ := norm_window_mul_le (t := t) (P := 3 ^ (t / 2)) (J := 2 * 3 ^ (ℓ - t / 2))
      (fun a ha x₀ => korobov_window hK (by omega) hP2 hc1 hc2 ha x₀) ha x₀
    rw [← hL] at hJ
    refine hJ.trans ?_
    -- the exponent comparison
    have hnat : (((ℓ : ℝ) + 1)) ^ 3 * (t : ℝ) ^ 2 ≤ ((t / 2 : ℕ) : ℝ) ^ 3 * (T : ℝ) ^ 2 := by
      exact_mod_cast mid_range_nat hT (by omega)
    have hX3 : X ^ 3 ≤ (((ℓ : ℝ) + 1) * Real.log 3) ^ 3 := pow_le_pow_left₀ hX0 hXhi 3
    have hA : korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2 ≤
        korobovGamma * Real.log ((3 ^ (t / 2) : ℕ) : ℝ) ^ 3 / (t * Real.log 3) ^ 2 := by
      rw [hlogP, div_le_div_iff₀ (pow_pos hTl 2) (pow_pos htl 2)]
      calc korobovGamma * X ^ 3 * (t * Real.log 3) ^ 2
          ≤ korobovGamma * (((ℓ : ℝ) + 1) * Real.log 3) ^ 3 * (t * Real.log 3) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX3 hγ.le) (by positivity)
        _ = korobovGamma * Real.log 3 ^ 5 * ((((ℓ : ℝ) + 1)) ^ 3 * (t : ℝ) ^ 2) := by ring
        _ ≤ korobovGamma * Real.log 3 ^ 5 * (((t / 2 : ℕ) : ℝ) ^ 3 * (T : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hnat (mul_nonneg hγ.le (by positivity))
        _ = korobovGamma * (((t / 2 : ℕ) : ℝ) * Real.log 3) ^ 3 * (T * Real.log 3) ^ 2 := by
            ring
    have hE := Real.exp_le_exp.2 (neg_le_neg hA)
    rw [hδ]
    calc ((2 * 3 ^ (ℓ - t / 2) : ℕ) : ℝ) * (3 * ((3 ^ (t / 2) : ℕ) : ℝ) *
          Real.exp (-(korobovGamma * Real.log ((3 ^ (t / 2) : ℕ) : ℝ) ^ 3 /
            (t * Real.log 3) ^ 2)))
        = 3 * ((2 * 3 ^ ℓ : ℕ) : ℝ) * Real.exp (-(korobovGamma *
            Real.log ((3 ^ (t / 2) : ℕ) : ℝ) ^ 3 / (t * Real.log 3) ^ 2)) := by
          rw [hL]
          push_cast
          ring
      _ ≤ 3 * ((2 * 3 ^ ℓ : ℕ) : ℝ) *
          Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) *
          ((2 * 3 ^ ℓ : ℕ) : ℝ) := by ring
  · -- `t ≥ 2ℓ + 2`: the whole window, then monotonicity in `t`
    have ht' : (2 : ℝ) * ℓ + 2 ≤ t := by exact_mod_cast (by omega : 2 * ℓ + 2 ≤ t)
    have hℓ' : (20 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hc1 : 3 / 2 * X < t * Real.log 3 := by
      have := mul_le_mul_of_nonneg_right ht' hl3.le
      nlinarith
    have hc2 : 8 * Real.log 3 < X := by nlinarith
    have hL2 : 2 ≤ 2 * 3 ^ ℓ := by
      have : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hk := korobov_window hK (t := t) (P := 2 * 3 ^ ℓ) (by omega) hL2 hc1 hc2 ha x₀
    refine hk.trans ?_
    have htT' : (t : ℝ) * Real.log 3 ≤ T * Real.log 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast htT) hl3.le
    have hA : korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2 ≤
        korobovGamma * X ^ 3 / (t * Real.log 3) ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hγ.le (by positivity)) (pow_pos htl 2)
        (pow_le_pow_left₀ htl.le htT' 2)
    have hE := Real.exp_le_exp.2 (neg_le_neg hA)
    rw [hδ]
    calc 3 * ((2 * 3 ^ ℓ : ℕ) : ℝ) * Real.exp (-(korobovGamma * X ^ 3 / (t * Real.log 3) ^ 2))
        ≤ 3 * ((2 * 3 ^ ℓ : ℕ) : ℝ) *
          Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) *
          ((2 * 3 ^ ℓ : ℕ) : ℝ) := by ring

/-! ## The product criterion -/

/-- **Criterion certificate.** If `39·10^6 T^2 ≤ ℓ^3` then `γ (log L)^3/(T log 3)^2 ≥ 13 log 3`,
so `3 δ ≤ 9 · 3^(-13) = 3^(-11)`; with `q + 2 ≤ 11 (s - 2)` this gives
`(3δ)^(s-2) ≤ 3^(-(q+2)) < L / (6·3^q)`. -/
theorem korobov_crit {ℓ q s T : ℕ} (hT0 : 0 < T) (hA : 39 * 10 ^ 6 * T ^ 2 ≤ ℓ ^ 3)
    (hs : q + 2 ≤ 11 * (s - 2)) :
    (3 * korDelta (2 * 3 ^ ℓ) T) ^ (s - 2) < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set X := Real.log ((2 * 3 ^ ℓ : ℕ) : ℝ) with hXdef
  have hXlo : (ℓ : ℝ) * Real.log 3 ≤ X := log_window_ge ℓ
  have hT : (0 : ℝ) < T := by exact_mod_cast hT0
  have hA' : 13 * Real.log 3 ≤ korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hc : (39 * 10 ^ 6 * (T : ℝ) ^ 2) ≤ (ℓ : ℝ) ^ 3 := by exact_mod_cast hA
    have hX3 : ((ℓ : ℝ) * Real.log 3) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hXlo 3
    have hγ : korobovGamma = 1 / (3 * 10 ^ 6) := rfl
    rw [hγ]
    calc 13 * Real.log 3 * ((T : ℝ) * Real.log 3) ^ 2
        = (39 * 10 ^ 6 * (T : ℝ) ^ 2) * Real.log 3 ^ 3 / (3 * 10 ^ 6) := by ring
      _ ≤ (ℓ : ℝ) ^ 3 * Real.log 3 ^ 3 / (3 * 10 ^ 6) := by gcongr
      _ = 1 / (3 * 10 ^ 6) * ((ℓ : ℝ) * Real.log 3) ^ 3 := by ring
      _ ≤ 1 / (3 * 10 ^ 6) * X ^ 3 := by gcongr
  have hE : Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) ≤ 1 / 3 ^ 13 := by
    calc _ ≤ Real.exp (-(13 * Real.log 3)) := Real.exp_le_exp.2 (neg_le_neg hA')
      _ = 1 / 3 ^ 13 := by
        rw [Real.exp_neg, show (13 : ℝ) * Real.log 3 = ((13 : ℕ) : ℝ) * Real.log 3 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
  have h3δ : 3 * korDelta (2 * 3 ^ ℓ) T ≤ 1 / 3 ^ 11 := by
    have hδ : korDelta (2 * 3 ^ ℓ) T =
        3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) := rfl
    rw [hδ]
    calc 3 * (3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)))
        ≤ 3 * (3 * (1 / 3 ^ 13)) := by gcongr
      _ = 1 / 3 ^ 11 := by norm_num
  have h0 : 0 ≤ 3 * korDelta (2 * 3 ^ ℓ) T := mul_nonneg (by norm_num) (korDelta_nonneg _ _)
  calc (3 * korDelta (2 * 3 ^ ℓ) T) ^ (s - 2) ≤ (1 / 3 ^ 11 : ℝ) ^ (s - 2) :=
        pow_le_pow_left₀ h0 h3δ _
    _ = 1 / 3 ^ (11 * (s - 2)) := by rw [div_pow, one_pow, ← pow_mul]
    _ ≤ 1 / 3 ^ (q + 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hs)
    _ < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add]
        have h1 : (1 : ℝ) ≤ 3 ^ ℓ := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℝ) < 3 ^ q := by positivity
        push_cast
        nlinarith

/-! ## Form A -/

/-- **Form A from Theorem 4, general parameters.** -/
theorem formA_korobov_of (hK : KorobovThm4Base2) {ℓ s H : ℕ} (hℓ : 20 ≤ ℓ) (hs3 : 3 ≤ s)
    (hT : 18 * (ℓ + 1) ^ 2 ≤ (conductor + s) ^ 2)
    (hA : 39 * 10 ^ 6 * (conductor + s) ^ 2 ≤ ℓ ^ 3)
    (hs : conductor + 2 ≤ 11 * (s - 2)) (hℓQ : ℓ ≤ conductor + s - 1)
    (hH : (s + 1) * (2 * 3 ^ ℓ) ≤ H) (hR : s ≤ 2 ^ 320) (hlow : 16544 < s) :
    FormA H (2 ^ 320) := by
  refine formA_of_windowBound (L := 2 * 3 ^ ℓ) (δ := korDelta (2 * 3 ^ ℓ) (conductor + s)) hs3
    ?_ ?_ (korDelta_nonneg _ _) ?_ (korobov_crit (by omega) hA hs) hH hR ?_
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact ⟨3 ^ m, by ring⟩
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hℓQ)
  · intro t ht1 ht2
    exact windowBound_korDelta hK hℓ hT (by omega) (by omega)
  · have h3 : 3 ≤ 3 ^ ℓ := Nat.le_self_pow (by omega) 3
    have := Nat.mul_le_mul_left s h3
    nlinarith

/-- The height inequality with `y = 2^113` as a variable: for `28 ≤ y`,
`(2^161 + 1) · 2 · 3^(16 y) ≤ 2^(32 y - 2)`, via `3^16 < 2^26`. -/
theorem korobov_height_of {y : ℕ} (hy : 28 ≤ y) :
    (2 ^ 161 + 1) * (2 * 3 ^ (16 * y)) ≤ 2 ^ (32 * y - 2) := by
  have h1 : (3 : ℕ) ^ (16 * y) ≤ 2 ^ (26 * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) y
  have h2 : (2 : ℕ) ^ 161 + 1 ≤ 2 ^ 162 := by norm_num
  calc (2 ^ 161 + 1) * (2 * 3 ^ (16 * y)) ≤ 2 ^ 162 * (2 * 2 ^ (26 * y)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_left 2 h1)
    _ = 2 ^ (163 + 26 * y) := by rw [pow_add]; ring
    _ ≤ 2 ^ (32 * y - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(2^161 + 1) · 2 · 3^(2^117) ≤ 2^(2^118 - 2)`: `korobov_height_of` at `y = 2^113`, then
`16 · 2^113 = 2^117` and `32 · 2^113 = 2^118`. No tower power is evaluated. -/
theorem korobov_height : (2 ^ 161 + 1) * (2 * 3 ^ 2 ^ 117) ≤ 2 ^ (2 ^ 118 - 2) := by
  have h117 : (2 : ℕ) ^ 117 = 16 * 2 ^ 113 := by norm_num
  have h118 : (2 : ℕ) ^ 118 = 32 * 2 ^ 113 := by norm_num
  have h := korobov_height_of (y := 2 ^ 113) (by norm_num)
  rw [← h117, ← h118] at h
  exact h

set_option exponentiation.threshold 512 in
/-- **Form A at Korobov height** (`ℓ = 2^117`, `s = 2^161`), from Theorem 4 only. -/
theorem formA_korobov (hK : KorobovThm4Base2) : FormA (2 ^ (2 ^ 118 - 2)) (2 ^ 320) :=
  formA_korobov_of hK (ℓ := 2 ^ 117) (s := 2 ^ 161) (by norm_num) (by norm_num)
    (by norm_num [conductor_value]) (by norm_num [conductor_value])
    (by norm_num [conductor_value]) (by norm_num [conductor_value]) korobov_height
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)

/-- **Density `1 / 2^2^2^118`, conditional on Korobov's Theorem 4 only.** For every `N`,
`⌊N / 2^2^2^118⌋` is at most the number of odd `n < N` that reach `1` within `⌊10.46 log n⌋`
Collatz steps and `⌊3.4881 log n⌋` Syracuse steps. -/
theorem density_of_korobov (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 118 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  density_of_formA_korobov (formA_korobov hK) N

end CollatzPosDens.Level.DesignP
