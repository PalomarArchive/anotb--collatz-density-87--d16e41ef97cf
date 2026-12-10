module

public import Level.FixedTime.Census

/-!
# Fixed binary time: clocks (T3) and reachability (T4)

* `clock_real`: from the exact identity
  `s 3^D = (t - θ) 2^L` with `θ ∈ [0, 1]`, the excess bound `2D ≤ L + 2Δ`,
  `Δ ≤ 2^{-52} log₂(s/t)`, `s ≥ 2^c t`, and a seed `t → 1` in `r` Syracuse and `k` Collatz steps
  with `2^k ≤ 8^r t`, `3r + 2 ≤ c/128`:
  `D + r ≤ 3.4881 log s` and `L + D + k ≤ 10.46 log s`. Pure real arithmetic; no lower bound
  on trajectory values is used (do not route through upstream `Time.lean`).
* `exists_reachable` (T4): every `X ≥ t 2^{aR 1}` is reachable at some `J ≥ 1`
  (largest `J` with `aR J ≤ log₂(X/t)`, using `overlap` and `grow`).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- **The clocks**, real-arithmetic core. -/
theorem clock_real {t s L D r k c : ℕ} (ht : 2 ^ 10 ≤ t) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hid : (s : ℝ) * 3 ^ D = (t - θ) * 2 ^ L) {Δ : ℝ} (hΔ : (2 * D : ℝ) ≤ L + 2 * Δ)
    (hΔs : Δ ≤ 2 ^ (-52 : ℤ) * Real.logb 2 (s / t)) (hst : (2 : ℝ) ^ c * t ≤ s)
    (hkr : 2 ^ k ≤ 8 ^ r * t) (hc : (3 * r + 2 : ℝ) ≤ c / 128) :
    ((D + r : ℕ) : ℝ) ≤ 3.4881 * Real.log s ∧ ((L + D + k : ℕ) : ℝ) ≤ 10.46 * Real.log s := by
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hst
  have htθ : (0 : ℝ) < t - θ := by linarith
  set a := Real.log 2 with ha
  set b := Real.log 3 with hb
  have ha1 := Real.log_two_gt_d9
  have ha2 := Real.log_two_lt_d9
  have hb1 := Real.log_three_gt_d9
  have hb2 := Real.log_three_lt_d9
  rw [← ha] at ha1 ha2
  rw [← hb] at hb1 hb2
  set lt := Real.log t with hlt
  set ℓ := Real.log s - lt with hℓ
  have hlt0 : 0 ≤ lt := Real.log_nonneg (by linarith)
  -- the identity in logarithms
  have hlog : Real.log s + D * b = Real.log (t - θ) + L * a := by
    have h := congrArg Real.log hid
    rw [Real.log_mul hs0.ne' (by positivity), Real.log_mul htθ.ne' (by positivity),
      Real.log_pow, Real.log_pow] at h
    exact h
  set E := Real.log (t - θ) - lt with hE
  have hE0 : E ≤ 0 := by
    have := Real.log_le_log htθ (show (t : ℝ) - θ ≤ t by linarith)
    linarith
  have hE1 : -(2 / t) ≤ E := by
    have hq : 0 < ((t : ℝ) - θ) / t := div_pos htθ ht0
    have h := Real.one_sub_inv_le_log_of_pos hq
    rw [Real.log_div htθ.ne' ht0.ne', inv_div] at h
    have e : 1 - (t : ℝ) / (t - θ) = -(θ / (t - θ)) := by field_simp; ring
    rw [e] at h
    have h2 : θ / (t - θ) ≤ 2 / t := by
      rw [div_le_div_iff₀ htθ ht0]
      nlinarith
    linarith
  have hid' : ℓ = L * a - D * b + E := by rw [hℓ, hE]; linarith
  -- the Syracuse count
  have hlogb : Real.logb 2 (s / t) = ℓ / a := by
    rw [Real.logb, Real.log_div hs0.ne' ht0.ne']
  have e52 : (2 : ℝ) ^ (-52 : ℤ) = 1 / 4503599627370496 := by norm_num
  rw [hlogb, e52] at hΔs
  have hΔa : Δ * a ≤ 1 / 4503599627370496 * ℓ := by
    have := mul_le_mul_of_nonneg_right hΔs (by linarith : (0 : ℝ) ≤ a)
    rwa [show 1 / 4503599627370496 * (ℓ / a) * a = 1 / 4503599627370496 * ℓ by
      field_simp] at this
  have hLa : 2 * D * a ≤ L * a + 2 * Δ * a := by
    have := mul_le_mul_of_nonneg_right hΔ (by linarith : (0 : ℝ) ≤ a)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDq : (D : ℝ) * 0.2876820718 ≤ D * (2 * a - b) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0
  have hDb : (D : ℝ) * 0.2876820718 ≤ ℓ * (1 + 2 / 4503599627370496) + 2 / t := by
    linarith
  -- the seed term: `ℓ ≥ c log 2 ≥ 128 (3r + 2) log 2`
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hℓc : (c : ℝ) * a ≤ ℓ := by
    have h := Real.log_le_log (by positivity) hst
    rw [Real.log_mul (by positivity) ht0.ne', Real.log_pow] at h
    rw [hℓ]
    linarith
  have hca : (c : ℝ) * 0.6931471803 ≤ c * a := mul_le_mul_of_nonneg_left ha1.le hc0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hrc : 384 * (r : ℝ) + 256 ≤ c := by linarith
  have h2t : 2 / (t : ℝ) ≤ 2 / 1024 := by
    rw [div_le_div_iff₀ ht0 (by norm_num)]
    linarith
  have hlogs : Real.log s = ℓ + lt := by rw [hℓ]; ring
  constructor
  · push_cast
    rw [hlogs]
    linarith
  · push_cast
    rw [hlogs]
    -- the Collatz count
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hka : (k : ℝ) * a ≤ 3 * r * a + lt := by
      have h : ((2 : ℕ) ^ k : ℝ) ≤ ((8 ^ r * t : ℕ) : ℝ) := by exact_mod_cast hkr
      push_cast at h
      have h' := Real.log_le_log (by positivity) h
      rw [Real.log_pow, Real.log_mul (by positivity) ht0.ne', Real.log_pow,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h'
      push_cast at h'
      linarith
    have hDa : (D : ℝ) * a ≤ D * 0.6931471808 := mul_le_mul_of_nonneg_left ha2.le hD0
    have hDb3 : (D : ℝ) * b ≤ D * 1.0986122888 := mul_le_mul_of_nonneg_left hb2.le hD0
    have hra : (r : ℝ) * a ≤ r * 0.6931471808 := mul_le_mul_of_nonneg_left ha2.le hr0
    have hpos : (0 : ℝ) ≤ ℓ + lt := by linarith
    have hRa : 0.6931471803 * (ℓ + lt) ≤ a * (ℓ + lt) := mul_le_mul_of_nonneg_right ha1.le hpos
    have hmain : ((L : ℝ) + D + k) * a ≤ 10.46 * (ℓ + lt) * a := by linarith
    exact le_of_mul_le_mul_right hmain (by linarith)

namespace Sched

variable {σ : Sched}

/-- `ℓ_d(X) = log₂(X/t) - S_J + d log₂ 3`. -/
theorem ell_eq {J : ℕ} {X : ℝ} (hX : 0 < X) {t : ℕ} (ht : 1 ≤ t) (d : ℕ) :
    σ.ell J X t d = Real.logb 2 (X / t) - σ.S J + d * L3 := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [ell, show X * 3 ^ d / (t * 2 ^ σ.S J) = X / t * 3 ^ d / 2 ^ σ.S J by field_simp,
    Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  simp only [L3]
  ring

/-- Reachability from the endpoints: `aR J ≤ log₂(X/t) ≤ bR J` gives `Reachable J X t`. -/
theorem reachable_of_mem {J : ℕ} {X : ℝ} (hX : 0 < X) {t : ℕ} (ht : 1 ≤ t)
    (ha : σ.aR J ≤ Real.logb 2 (X / t)) (hb : Real.logb 2 (X / t) ≤ σ.bR J) :
    σ.Reachable J X t := by
  refine ⟨hX, fun d hd1 hd2 => ?_⟩
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  rw [ell_eq hX ht]
  unfold aR at ha
  unfold bR at hb
  have h1 : (σ.dminF J : ℝ) ≤ d := by exact_mod_cast hd1
  have h2 : (d : ℝ) ≤ σ.dmaxF J := by exact_mod_cast hd2
  constructor
  · nlinarith
  · nlinarith

/-- **(T4) Reachability.** -/
theorem exists_reachable (hσ : σ.Good) {t : ℕ} (ht : 1 ≤ t) {X : ℝ}
    (hX : (t : ℝ) * 2 ^ σ.aR 1 ≤ X) : ∃ J, 1 ≤ J ∧ σ.Reachable J X t := by
  classical
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set y := Real.logb 2 (X / t) with hy
  have hy1 : σ.aR 1 ≤ y := by
    rw [hy, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), le_div_iff₀ ht0]
    linarith
  have hgrow : ∀ n : ℕ, σ.aR 1 + n ≤ σ.aR (1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hσ.grow (1 + n) (by omega)
      push_cast
      rw [show 1 + (n + 1) = 1 + n + 1 by ring]
      linarith
  have hex : ∃ J, 1 ≤ J ∧ y < σ.aR (J + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y - σ.aR 1)
    refine ⟨n + 1, by omega, ?_⟩
    have := hgrow (n + 1)
    rw [show 1 + (n + 1) = n + 1 + 1 by ring] at this
    push_cast at this
    linarith
  set J := Nat.find hex with hJ
  obtain ⟨hJ1, hJy⟩ := Nat.find_spec hex
  refine ⟨J, hJ1, reachable_of_mem hX0 ht ?_ ?_⟩
  · rcases Nat.lt_or_ge J 2 with h | h
    · have : J = 1 := by omega
      rw [this]
      exact hy1
    · have hmin := Nat.find_min hex (show J - 1 < J by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [show J - 1 + 1 = J by omega] at this
  · exact (hJy.trans_le (hσ.overlap J hJ1)).le

end Sched

end CollatzPosDens.Level.FixedTime
