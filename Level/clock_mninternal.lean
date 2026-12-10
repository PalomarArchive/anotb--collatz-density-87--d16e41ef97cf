module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CollatzPosDens.Definitions
public import CollatzPosDens.Maps.Admissible
public import CollatzPosDens.Maps.InverseOrbit
public import CollatzPosDens.Maps.Offset
public import CollatzPosDens.Maps.SyrPeriodic
public import CollatzPosDens.Maps.Valsum
public import CollatzPosDens.Recipe.Qstar
public import CollatzPosDens.Recipe.TargetExp
public import CollatzPosDens.Seed.GoodSeed
public import CollatzPosDens.Seed.Pullback
public import CollatzPosDens.Main.MnInternal
public import CollatzPosDens.Main.CountSuperset
public import CollatzPosDens.OrdinaryTime.LogSourceLower
public import CollatzPosDens.OrdinaryTime.Kappa
public import CollatzPosDens.OrdinaryTime.Time
public import CollatzPosDens.OrdinaryTime.CkAccelTime
public import Level.Defs

/-!
# The r-step seed interface

`GoodSeedR t M` (see the shared definitions) replaces the one-step relation `3M + 1 = 2^a t` of
`CollatzPosDens.GoodSeed` by at most `seedStepBound = 2^320` Syracuse steps from `M` to the odd
part of `t` (with a matching Collatz path of `k` steps, `2^k t ≤ 8^r M`), and the upper bound by
`M < 2^seedHeight t`, `seedHeight = 2^351`.

This file proves
* `div_rpow_mul_levelConstant_le_ncard_reach`: the joint count of `Main/MnInternal.lean` for a
  given `GoodSeedR t M`, with the constant `levelConstant = 2^2^353`;
* `density_of_goodSeedR_one`: the challenge's joint `t = 1` count with density `1 / 2^2^353`.

The repository lemmas `le_log_of_mem_sources` and `length_fullWord_add_one_le_kappa_mul_log`
take a `GoodSeed` (they only use its fields `odd` and `lower`) and rely on private helpers, so
they are copied here with the two fields as hypotheses. The Kappa bound is strengthened to
`d + 1 + log(x/t)/10^7 ≤ (34881/10000) log(x/t)` using the explicit residual
`ckAccelResidual_eq`; since every counted source satisfies `x ≥ 2^covExp M`, `log (x/t)/10^7`
exceeds `3 · 2^320`, which absorbs the `r ≤ 2^320` extra Syracuse steps (accelerated clock)
and the `3 r log 2` extra cost of the `k` Collatz steps (ordinary clock).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level


/-! ## Copy of `OrdinaryTime/LogSourceLower.lean` with the seed fields as hypotheses -/

/-- Copy of the private `logSourceLower_block`. -/
private theorem lvLog_block {b : ℕ} {u : ℤ} {K : ℕ} {w : Word}
    (hw : w ∈ firstCrossing b u K) {R : ℚ} (hR : 2 * 2 ^ b ≤ R) :
    0 < src w R ∧
      Real.log (R : ℝ) + b * Real.log (4 / 3) - (rb b - u + 2) * Real.log 2 ≤
        Real.log (src w R : ℝ) := by
  have hA := eq_weight_mul_src_add_off w R
  have hoff := off_lt_two_pow_of_mem_firstCrossing hw
  have hω := Word.weight_pos w
  have hωle := weight_le_of_mem_firstCrossing hw
  have h2b : (0 : ℚ) < 2 ^ b := by positivity
  have h1 : R / 2 < w.weight * src w R := by linarith
  have hs : 0 < src w R := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨hs, ?_⟩
  have h2 : R / 2 < (2 : ℚ) ^ (1 + rb b - u) * (3 / 4) ^ b * src w R :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hωle.le hs.le)
  have h3 : (R : ℝ) / 2 < (2 : ℝ) ^ (1 + rb b - u) * (3 / 4) ^ b * (src w R : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).2 h2
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by linarith : (0 : ℚ) < R)
  have hspos : (0 : ℝ) < src w R := by exact_mod_cast hs
  have h4 := Real.log_lt_log (by positivity) h3
  rw [Real.log_div hRpos.ne' two_ne_zero, Real.log_mul (by positivity) hspos.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_pow,
    show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv] at h4
  push_cast at h4
  linarith

/-- Copy of the private `logSourceLower_endpoint`. -/
private theorem lvLog_endpoint {t₁ : ℕ} (hodd : Odd t₁) (ht₁ : targetFloor ≤ t₁)
    {n : ℕ} {h : Fin n → Word} (hh : h ∈ centralHistories (t₁ : ℚ) n) {j : ℕ}
    (hj : j ≤ n) : 2 * 2 ^ scale j ≤ historyEndpointAt (t₁ : ℚ) h j := by
  have hh' : h ∈ centralHistories ((t₁ : ℤ) : ℚ) n := by rwa [Int.cast_natCast]
  obtain ⟨m, hm, -, hmge⟩ :=
    historyEndpointAt_large (by exact_mod_cast hodd) (by exact_mod_cast ht₁) hh' hj
  rw [Int.cast_natCast] at hm
  rw [hm]
  exact (two_mul_two_pow_le_sixteen_pow (le_trans (by norm_num) (sixteen544_le_scale j))).trans
    (by exact_mod_cast hmge)

/-- Copy of the private `logSourceLower_history`. -/
private theorem lvLog_history {t₁ : ℕ} (hodd : Odd t₁) (ht₁ : targetFloor ≤ t₁)
    {n : ℕ} {h : Fin n → Word} (hh : h ∈ centralHistories (t₁ : ℚ) n) {j : ℕ}
    (hj : j ≤ n) :
    Real.log t₁ + (∑ i ∈ Finset.range j, (scale i : ℝ)) * Real.log (4 / 3) -
        2 * (j : ℝ) * Real.log 2 ≤
      Real.log (historyEndpointAt (t₁ : ℚ) h j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j < n := hj
    have hR := lvLog_endpoint hodd ht₁ hh hjn.le
    have hw : h ⟨j, hjn⟩ ∈ firstCrossing (scale j) (rb (scale j)) (cap j) :=
      centralFamily_subset_firstCrossing _ _ (selectedTuples_mem_centralFamily hh.1 ⟨j, hjn⟩)
    have hblk := (lvLog_block hw hR).2
    rw [← historyEndpointAt_succ (t₁ : ℚ) h hjn] at hblk
    have := ih hjn.le
    rw [Finset.sum_range_succ]
    push_cast
    simp only [sub_self, zero_add] at hblk
    linarith

/-- Copy of the private `logSourceLower_absorb`. -/
private theorem lvLog_absorb {n B bₙ r u S lM lR lx : ℝ}
    (hhist : lM + S * Real.log (4 / 3) - 2 * n * Real.log 2 ≤ lR)
    (hblk : lR + bₙ * Real.log (4 / 3) - (r - u + 2) * Real.log 2 ≤ lx)
    (hS : S + bₙ = B) (hu : 0 ≤ u) (hr : r ≤ 3 / 10 * bₙ) (hbn : bₙ ≤ 16544 + B / 100 + n)
    (hn : 0 ≤ n) (hN : 2 ^ 22 * (n + 1) ≤ B) (hlM : 24816 / 5 * Real.log 2 ≤ lM) :
    28559 / 100000 * B ≤ lx := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL7 : Real.log 2 < 0.694 := log_two_bounds.2
  have hF : (287682 / 10 ^ 6 : ℝ) < Real.log (4 / 3) := log_four_thirds_gt
  have hB : 0 ≤ B := le_trans (by positivity) hN
  have hSF : S * Real.log (4 / 3) + bₙ * Real.log (4 / 3) = B * Real.log (4 / 3) := by
    rw [← add_mul, hS]
  nlinarith [mul_le_mul_of_nonneg_right hr hL.le, mul_le_mul_of_nonneg_right hbn hL.le,
    mul_le_mul_of_nonneg_right hN hL.le, mul_le_mul_of_nonneg_left hF.le hB,
    mul_le_mul_of_nonneg_left hL7.le hB, mul_nonneg hu hL.le, mul_nonneg hn hL.le]

/-- `le_log_of_mem_sources` with the seed fields `odd` and `lower` as hypotheses: for
`x ∈ 𝒮_{n,X}(t₁)` and `n ≥ J_c`, `log(x/t) ≥ (28559/100000) B_*(n)`. -/
theorem le_log_of_mem_sources_of_odd {t t₁ : ℕ} (ht : 0 < t) (hodd : Odd t₁)
    (hlow : 2 ^ seedShift * t < t₁) {n : ℕ}
    (hn : covGen ≤ n) (X : ℝ) {x : ℤ} (hx : x ∈ sources n X (t₁ : ℚ)) :
    (28559 / 100000 : ℝ) * scaleSum n ≤ Real.log ((x : ℝ) / t) := by
  obtain ⟨⟨h, w⟩, hp, hsrc⟩ := mem_sources.1 hx
  have hp' : IsSelectedPair n X (t₁ : ℚ) h w := hp
  have hσ : (2 : ℕ) ^ seedShift = targetFloor := by
    rw [seedShift_def, targetFloor_def, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
  have ht₁floor : targetFloor ≤ t₁ := by
    rw [← hσ]
    exact (Nat.le_mul_of_pos_right _ ht).trans hlow.le
  have hR := lvLog_endpoint hodd ht₁floor hp'.mem_centralHistories le_rfl
  rw [historyEndpointAt_of_le _ _ le_rfl] at hR
  obtain ⟨hxpos, hblk⟩ := lvLog_block hp'.mem_firstCrossing hR
  simp only at hsrc
  rw [hsrc] at hxpos
  rw [hsrc, Rat.cast_intCast, historyEndpoint] at hblk
  have hxpos' : (0 : ℝ) < x := by exact_mod_cast hxpos
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [Real.log_div hxpos'.ne' htpos.ne']
  have hlM : 24816 / 5 * Real.log 2 ≤ Real.log t₁ - Real.log t := by
    have h2 : (2 : ℝ) ^ seedShift * t ≤ t₁ := by exact_mod_cast hlow.le
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) htpos.ne', Real.log_pow, seedShift_eq] at this
    have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
    push_cast at this
    linarith
  have hhist := lvLog_history hodd ht₁floor hp'.mem_centralHistories le_rfl
  set lR := Real.log (historyEndpointAt (t₁ : ℚ) h n : ℝ)
  set S := ∑ i ∈ Finset.range n, (scale i : ℝ)
  set u : ℝ := (historyShift n X (t₁ : ℚ) h : ℝ)
  have hhist' : (Real.log t₁ - Real.log t) + S * Real.log (4 / 3) -
      2 * (n : ℝ) * Real.log 2 ≤ lR - Real.log t := by linarith
  have hblk' : (lR - Real.log t) + scale n * Real.log (4 / 3) -
      (rb (scale n) - u + 2) * Real.log 2 ≤ Real.log x - Real.log t := by
    push_cast at hblk
    linarith
  refine lvLog_absorb hhist' hblk' ?_ (by positivity)
    (by linarith [(rb_bounds ((by norm_num : 256 ≤ 16544).trans (sixteen544_le_scale n))).2,
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ scale n)])
    (scale_le_scaleSum_div_hundred n) (Nat.cast_nonneg n)
    (by exact_mod_cast two_pow_twentyTwo_mul_succ_le_scaleSum n hn) hlM
  rw [scaleSum, Finset.sum_range_succ]
  push_cast
  rfl

/-! ## Copy of `OrdinaryTime/Kappa.lean`, with an explicit slack `log(x/t)/10^7` -/

open Real in
/-- Copy of the private `kappa_gamma_bounds`. -/
private theorem lvKappa_gamma_bounds :
    log (4 / 3) - 1 / 12288 ≤ 2 * log 2 - log (3 + 1 / 4096) ∧
      2 * log 2 - log (3 + 1 / 4096) ≤ log (4 / 3) := by
  have h43 : log (4 / 3 : ℝ) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast; ring
  have hθ : log (3 + 1 / 4096 : ℝ) = log 3 + log (1 + 1 / 12288) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 12288 by norm_num)
  have h2 : 0 ≤ log (1 + 1 / 12288 : ℝ) := log_nonneg (by norm_num)
  constructor <;> linarith

/-- The absorption step of `Kappa.lean` keeping a slack: from
`c_gain (d + 1) ≤ ℓ + (F/9000 + 219/250000) B` and `(28559/100000) B ≤ ℓ`, conclude
`d + 1 + ℓ / 10^7 ≤ (34881/10000) ℓ`. The slack fits in the residual of `ckAccelResidual_eq`. -/
private theorem lvKappa_absorb {γ ℓ F B d : ℝ} (hγlo : F - 1 / 12288 ≤ γ)
    (hγpos : 0 < γ) (hF0 : 287682 / 10 ^ 6 < F) (hB0 : 0 ≤ B)
    (hℓ : 28559 / 100000 * B ≤ ℓ)
    (hstep : γ * (d + 1) ≤ ℓ + (F / 9000 + 219 / 250000) * B) :
    d + 1 + ℓ / 10 ^ 7 ≤ 34881 / 10000 * ℓ := by
  have hres := ckAccelResidual_eq (K := ℝ)
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have q1 : (F / 9000 + 219 / 250000) * B ≤
      (F / 9000 + 219 / 250000) * (100000 / 28559 * ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have q2 : (1 + (F / 9000 + 219 / 250000) * (100000 / 28559) + γ / 10 ^ 7) * ℓ ≤
      34881 / 10000 * γ * ℓ :=
    mul_le_mul_of_nonneg_right (by linarith) hℓ0
  exact le_of_mul_le_mul_right
    (by linarith : (d + 1 + ℓ / 10 ^ 7) * γ ≤ 34881 / 10000 * ℓ * γ) hγpos

open Real in
/-- `length_fullWord_add_one_le_kappa_mul_log` with the seed fields as hypotheses and an
explicit slack: `d + 1 + log(x/t)/10^7 ≤ (34881/10000) log (x / t)`. -/
theorem length_fullWord_add_one_add_le_kappa_mul_log {t t₁ : ℕ} (hodd : Odd t₁)
    (hlow : 2 ^ seedShift * t < t₁) (ht : 0 < t)
    {n : ℕ} (hn : covGen ≤ n) {X : ℝ} {h : Fin n → Word} {w : Word}
    (hp : IsSelectedPair n X t₁ h w) :
    ((fullWord h w).length + 1 : ℝ) + log ((selectedPairSource t₁ h w : ℝ) / t) / 10 ^ 7 ≤
      (34881 / 10000 : ℝ) * log ((selectedPairSource t₁ h w : ℝ) / t) := by
  have hσ : (2 : ℕ) ^ seedShift = targetFloor := by
    rw [seedShift_def, targetFloor_def, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
  have ht₁floor : targetFloor ≤ t₁ := by
    rw [← hσ]
    exact (Nat.le_mul_of_pos_right _ ht).trans hlow.le
  have hp' : IsSelectedPair n X ((t₁ : ℤ) : ℚ) h w := by rwa [Int.cast_natCast]
  have htel := valSum_fullWord_mul_log_two_le (by exact_mod_cast hodd)
    (by exact_mod_cast ht₁floor) hp'
  simp only [Int.cast_natCast] at htel
  have hval := valSum_fullWord_mul_log_two_ge hp
  obtain ⟨z, hz⟩ := hp.exists_intCast_eq_selectedPairSource
  have hlogx := le_log_of_mem_sources_of_odd ht hodd hlow hn X
    (src_mem_sources (p := (h, w)) hp hz)
  rw [hz, Rat.cast_intCast] at htel ⊢
  have hWB : 9000 * (widthSum n : ℝ) ≤ scaleSum n := by
    exact_mod_cast nine_thousand_mul_widthSum_le_scaleSum n hn
  have hN : (2 ^ 22 * (n + 1) : ℝ) ≤ scaleSum n := by
    exact_mod_cast two_pow_twentyTwo_mul_succ_le_scaleSum n hn
  have hbn := scale_le_scaleSum_div_hundred n
  have hguard := ckLengthGuard
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hlogt₁ : 66176 * log 2 ≤ log t₁ - log t := by
    have h2 : (2 : ℝ) ^ seedShift * t ≤ t₁ := by exact_mod_cast hlow.le
    have := log_le_log (by positivity) h2
    rw [log_mul (by positivity) ht0.ne', log_pow, seedShift_eq] at this
    push_cast at this
    linarith
  have hBpos : (0 : ℝ) < scaleSum n :=
    lt_of_lt_of_le (by positivity) hN
  have hz0 : (z : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div, log_zero] at hlogx
    linarith
  rw [log_div hz0 ht0.ne'] at hlogx ⊢
  obtain ⟨hγlo, hγhi⟩ := lvKappa_gamma_bounds
  set ℓ := log (z : ℝ) - log t with hℓ
  set d : ℝ := ((fullWord h w).length : ℝ)
  set L := log 2
  set F := log (4 / 3)
  set B : ℝ := (scaleSum n : ℝ)
  set W : ℝ := (widthSum n : ℝ)
  set γ := 2 * L - log (3 + 1 / 4096) with hγ
  have hLpos : 0 < L := log_pos one_lt_two
  have hL7 : L < 347 / 500 := by have := log_two_bounds.2; norm_num at this ⊢; linarith
  have hF0 : (287682 / 10 ^ 6 : ℝ) < F := log_four_thirds_gt
  have hFL : F ≤ L := log_le_log (by norm_num) (by norm_num)
  have hγpos : 0 < γ := by linarith
  have hB0 : 0 ≤ B := hBpos.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p1 : F * W ≤ F * (B / 9000) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have p2 : (2 * n + 1 + n / 8 : ℝ) * L ≤ 9 / 4 * (n + 1) * (347 / 500) := by
    have : (2 * n + 1 + n / 8 : ℝ) ≤ 9 / 4 * (n + 1) := by linarith
    calc (2 * n + 1 + n / 8 : ℝ) * L ≤ 9 / 4 * (n + 1) * L :=
          mul_le_mul_of_nonneg_right this hLpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hL7.le (by positivity)
  have p2' : 9 / 4 * (n + 1) * (347 / 500 : ℝ) ≤ B / 10 ^ 6 := by
    have h1 : (n + 1 : ℝ) ≤ B / 2 ^ 22 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 9 / 4 * (347 / 500) by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hguard.le hB0
    linarith
  have p3 : (scale n : ℝ) * L ≤ (16544 + B / 100 + n) * L :=
    mul_le_mul_of_nonneg_right hbn hLpos.le
  have p4 : B * L ≤ B * (7 / 10) := mul_le_mul_of_nonneg_left (by linarith) hB0
  have hstep : γ * (d + 1) ≤ ℓ + (F / 9000 + 219 / 250000) * B := by
    have s1 : (2 * L - log (3 + 1 / 4096)) * d ≤
        log (z : ℝ) - log t₁ + F * W + (2 * n + 1) * L + scale n / 8 * L := by
      linarith only [htel, hval]
    rw [hγ]
    linarith only [s1, p1, p2, p2', p3, p4, hγhi, hγ, hFL, hlogt₁, hLpos, hℓ]
  exact lvKappa_absorb hγlo hγpos hF0 hB0 hlogx hstep

/-! ## The extra steps fit in the slack -/

open Real in
/-- If `x ≥ 2^c t₁` with `t₁ > 2^seedShift t`, `r ≤ R` and `3·10^10 R ≤ 693 c`, then
`3 r ≤ log(x/t) / 10^7` (indeed `log (x/t) ≥ c log 2 > 0.693 c ≥ 3·10^7 R`). -/
theorem three_mul_le_log_div_of_le {t t₁ r c R : ℕ} (ht : 0 < t) (hlow : 2 ^ seedShift * t < t₁)
    (hcR : 30000000000 * R ≤ 693 * c) (hr : r ≤ R) {x : ℝ} (hbig : (2 : ℝ) ^ c * t₁ ≤ x) :
    3 * (r : ℝ) ≤ log (x / t) / 10 ^ 7 := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have htt₁ : (t : ℝ) ≤ t₁ := by
    have : t ≤ t₁ := (Nat.le_mul_of_pos_left t (Nat.two_pow_pos _)).trans hlow.le
    exact_mod_cast this
  have ht₁pos : (0 : ℝ) < t₁ := htpos.trans_le htt₁
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hbig
  have hL : (693 / 1000 : ℝ) < log 2 := by
    have := log_two_gt_d9; linarith
  have hlog : (c : ℝ) * log 2 ≤ log (x / t) := by
    have h1 := log_le_log (by positivity) hbig
    rw [log_mul (by positivity) ht₁pos.ne', log_pow] at h1
    have h2 := log_le_log htpos htt₁
    rw [log_div hxpos.ne' htpos.ne']
    linarith
  have hrc : (30000000000 : ℝ) * r ≤ 693 * c := by
    have : 30000000000 * r ≤ 693 * c := (Nat.mul_le_mul_left _ hr).trans hcR
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hL.le hc0]

/-- The numeric side condition at `c = covExp = 2^352`, `R = seedStepBound = 2^320`. -/
theorem covExp_stepBound : 30000000000 * seedStepBound ≤ 693 * covExp := by
  rw [covExp_def, seedStepBound_def, show (352 : ℕ) = 320 + 32 from rfl, pow_add]
  generalize (2 : ℕ) ^ 320 = y
  calc 30000000000 * y ≤ (693 * 2 ^ 32) * y := Nat.mul_le_mul_right _ (by norm_num)
    _ = 693 * (y * 2 ^ 32) := by ring

/-! ## Ordinary clock (adapted from `OrdinaryTime/Time.lean`) -/

/-- Copy of the private `time_exists_src_eq_collatz_iterate`: if `w` is admissible from a
positive odd integer `R`, then `src(w, R)` is a natural number `m` with
`T^{|w| + A(w)}(m) = R`. -/
private theorem lvTime_exists_src_eq_collatz_iterate :
    ∀ (w : Word) {R : ℕ}, 0 < R → Odd R → Admissible (R : ℚ) w →
      ∃ m : ℕ, src w R = m ∧ collatz^[w.length + Word.valSum w] m = R
  | [], R, _, _, _ => ⟨R, by simp⟩
  | a :: v, R, hpos, hodd, hw => by
    rw [show a :: v = [a] ++ v from rfl, admissible_append] at hw
    obtain ⟨ha, hv⟩ := hw
    have ha' : Admissible ((R : ℤ) : ℚ) [a] := by rwa [Int.cast_natCast]
    have hposZ : (0 : ℤ) < R := by exact_mod_cast hpos
    have hoddZ : Odd (R : ℤ) := by exact_mod_cast hodd
    obtain ⟨m, k, hm, hk, hmk⟩ :=
      ha'.exists_collatz_iterate_inverseOrbit hposZ hoddZ (i := 0) (by simp)
    obtain ⟨z, hz, hzpos, hzodd⟩ := ha'.exists_src_eq_pos_odd hposZ hoddZ
    rw [Int.cast_natCast] at hm hk hz
    have hsm : src [a] (R : ℚ) = m := by
      rw [← hm]; rfl
    have hkR : k = R := by
      rw [inverseOrbit_zero] at hk; exact_mod_cast hk.symm
    have hzm : (z : ℤ) = m := by
      have := hz.symm.trans hsm; exact_mod_cast this
    have hmpos : 0 < m := by omega
    have hmodd : Odd m := by
      have : Odd (m : ℤ) := hzm ▸ hzodd
      exact_mod_cast this
    rw [hsm] at hv
    obtain ⟨p, hp, hpm⟩ := lvTime_exists_src_eq_collatz_iterate v hmpos hmodd hv
    refine ⟨p, ?_, ?_⟩
    · rw [show a :: v = [a] ++ v from rfl, src_append, hsm, hp]
    · simp only [List.getElem_cons_zero] at hmk
      rw [List.length_cons, Word.valSum_cons,
        show v.length + 1 + ((a : ℕ) + Word.valSum v) =
          (1 + (a : ℕ)) + (v.length + Word.valSum v) by ring,
        Function.iterate_add_apply, hpm, hmk, hkR]

open Real in
/-- **Ordinary clock for an r-step seed.** Let `t ≥ 1`, `t₁` odd with `2^{σ_sd} t < t₁`, and
`T^k(t₁) = t` with `2^k t ≤ 8^r t₁`, `r ≤ R`, `3·10^10 R ≤ 693 c`. Every source
`x ∈ 𝒮_{n,X}(t₁)` (`n ≥ J_c`) with `x ≥ 2^c t₁` reaches `t` under the Collatz map within
`⌊(523/50) log (x / t)⌋₊` steps. -/
theorem collatzWithin_of_mem_sources_of_reach {t t₁ : ℕ} (ht : 0 < t) (hodd : Odd t₁)
    (hlow : 2 ^ seedShift * t < t₁) {c R r k : ℕ} (hcR : 30000000000 * R ≤ 693 * c)
    (hr : r ≤ R) (hk : collatz^[k] t₁ = t) (hkr : 2 ^ k * t ≤ 8 ^ r * t₁) {n : ℕ}
    (hn : covGen ≤ n) {X : ℝ} {x : ℤ} (hx : x ∈ sources n X (t₁ : ℚ))
    (hbig : (2 : ℝ) ^ c * t₁ ≤ x) :
    ReachWithin collatz t x.toNat ⌊(523 / 50 : ℝ) * Real.log ((x : ℝ) / t)⌋₊ := by
  have hsmall := three_mul_le_log_div_of_le ht hlow hcR hr hbig
  obtain ⟨⟨h, w⟩, hp, hsrc⟩ := mem_sources.1 hx
  have hp : IsSelectedPair n X t₁ h w := hp
  set W := fullWord h w with hW
  have hadm : Admissible (t₁ : ℚ) W := by
    rw [hW, fullWord, admissible_append]
    refine ⟨admissible_concatWord_of_mem_centralHistories hp.mem_centralHistories, ?_⟩
    have := hp.admissible
    rwa [historyEndpoint_eq_src] at this
  have hsrcW : src W (t₁ : ℚ) = x := by
    rw [← hsrc, historyEndpoint_eq_src, hW, fullWord, src_append]
  obtain ⟨m, hm, hmM⟩ := lvTime_exists_src_eq_collatz_iterate W hodd.pos hodd hadm
  have hxm : x = m := by
    have := hsrcW.symm.trans hm; exact_mod_cast this
  subst hxm
  have hiter : collatz^[k + (W.length + Word.valSum W)] m = t := by
    rw [Function.iterate_add_apply, hmM, hk]
  refine ⟨_, ?_, by simpa using hiter⟩
  have hp' : IsSelectedPair n X ((t₁ : ℤ) : ℚ) h w := by rwa [Int.cast_natCast]
  have ht₁floor : targetFloor ≤ t₁ := by
    have hσ : (2 : ℕ) ^ seedShift = targetFloor := by
      rw [seedShift_def, targetFloor_def, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
    rw [← hσ]
    exact (Nat.le_mul_of_pos_right _ ht).trans hlow.le
  have htel := valSum_fullWord_mul_log_two_le (by exact_mod_cast hodd)
    (by exact_mod_cast ht₁floor) hp'
  simp only [Int.cast_natCast] at htel
  clear ht₁floor
  have hkap := length_fullWord_add_one_add_le_kappa_mul_log hodd hlow ht hn hp
  rw [← hW] at htel hkap
  have hxR : ((selectedPairSource (t₁ : ℚ) h w : ℚ) : ℝ) = (m : ℝ) := by
    rw [selectedPairSource, hsrc]; push_cast; rfl
  rw [hxR] at htel hkap
  have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := rfl
  simp only [hcast] at hsmall hbig ⊢
  clear_value W
  clear hxR hx hp hp' hsrc hsrcW hadm hW hm
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht₁pos : (0 : ℝ) < t₁ := by exact_mod_cast hodd.pos
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hbig
  set ℓ := log ((m : ℝ) / t) with hℓ
  have hℓeq : ℓ = log (m : ℝ) - log t := log_div hmpos.ne' htpos.ne'
  set d : ℝ := (W.length : ℝ) with hd
  set A : ℝ := (Word.valSum W : ℝ) with hA
  set L := log 2 with hL
  set θ := log (3 + 1 / 4096) with hθ
  have hLpos : 0 < L := log_pos one_lt_two
  have hseed : (k : ℝ) * L ≤ log t₁ - log t + 3 * r * L := by
    have h1 : (2 : ℝ) ^ k * t ≤ (8 : ℝ) ^ r * t₁ := by exact_mod_cast hkr
    have h2 := log_le_log (by positivity) h1
    have h8 : log ((8 : ℝ) ^ r) = 3 * r * L := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, log_pow]; push_cast; ring
    rw [log_mul (by positivity) htpos.ne', log_mul (by positivity) ht₁pos.ne', log_pow,
      h8] at h2
    linarith
  have hlog3 : log 3 ≤ 317 / 200 * L := by
    have := logb_two_three_bounds.2
    rw [logb, div_lt_iff₀ hLpos] at this
    linarith
  have hθhi : θ ≤ log 3 + 1 / 12288 := by
    have hθeq : θ = log 3 + log (1 + 1 / 12288) := by
      rw [hθ, ← log_mul (by norm_num) (by norm_num)]; norm_num
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 12288 by norm_num)
    linarith
  have hL2 := log_two_gt_693147180
  have hres := ckOrdinaryResidual_eq (K := ℝ)
  have hθpos : 0 < θ := log_pos (by norm_num)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hconst : (34881 / 10000 : ℝ) * (L + θ) + 1 ≤ 523 / 50 * L := by
    rw [← hL] at hL2
    nlinarith
  have hrL : ((k + (W.length + Word.valSum W) : ℕ) : ℝ) * L ≤
      (34881 / 10000 * (L + θ) + 1) * ℓ := by
    have e : ((k + (W.length + Word.valSum W) : ℕ) : ℝ) * L =
        d * L + A * L + (k : ℝ) * L := by
      rw [hd, hA]; push_cast; ring
    have k1 : (d + 1 + ℓ / 10 ^ 7) * (L + θ) ≤ (34881 / 10000 * ℓ) * (L + θ) :=
      mul_le_mul_of_nonneg_right hkap (by positivity)
    have k2 : (3 * (r : ℝ)) * L ≤ (ℓ / 10 ^ 7) * L :=
      mul_le_mul_of_nonneg_right hsmall hLpos.le
    have k3 : 0 ≤ (ℓ / 10 ^ 7) * θ := mul_nonneg (by positivity) hθpos.le
    rw [e]
    linarith
  have hfin : ((k + (W.length + Word.valSum W) : ℕ) : ℝ) ≤ 523 / 50 * ℓ := by
    have : ((k + (W.length + Word.valSum W) : ℕ) : ℝ) * L ≤ (523 / 50 * ℓ) * L := by
      have := mul_le_mul_of_nonneg_right hconst hℓ0
      nlinarith
    exact le_of_mul_le_mul_right this hLpos
  exact Nat.le_floor hfin

/-! ## Accelerated clock (adapted from `OrdinaryTime/CkAccelTime.lean`) -/

open Real in
/-- **Accelerated clock for an r-step seed.** Let `t ≥ 1`, `t₁` odd with `2^{σ_sd} t < t₁` and
`collatzAccel^[r] t₁ = t / 2^{v₂(t)}`, `r ≤ R`, `3·10^10 R ≤ 693 c`. Every source
`x ∈ 𝒮_{n,X}(t₁)` (`n ≥ J_c`) with `x ≥ 2^c t₁` reaches `t / 2^{v₂(t)}` under `collatzAccel`
within `⌊(34881/10000) log(x/t)⌋₊` steps. -/
theorem collatzAccelWithin_of_mem_sources_of_reach {t t₁ : ℕ} (ht : 0 < t) (hodd : Odd t₁)
    (hlow : 2 ^ seedShift * t < t₁) {c R r : ℕ} (hcR : 30000000000 * R ≤ 693 * c)
    (hr : r ≤ R) (hreach : collatzAccel^[r] t₁ = t / 2 ^ padicValNat 2 t)
    {n : ℕ} (hn : covGen ≤ n) {X : ℝ} {x : ℤ} (hx : x ∈ sources n X (t₁ : ℚ))
    (hbig : (2 : ℝ) ^ c * t₁ ≤ x) :
    ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) x.toNat
      ⌊(34881 / 10000 : ℝ) * log ((x : ℝ) / t)⌋₊ := by
  have hsmall := three_mul_le_log_div_of_le ht hlow hcR hr hbig
  obtain ⟨⟨h, w⟩, hpair, hsrc⟩ := hx
  have hp : IsSelectedPair n X (t₁ : ℚ) h w := hpair
  dsimp only at hsrc
  set W := fullWord h w with hW
  have hadm : Admissible (t₁ : ℚ) W := by
    rw [hW, fullWord, admissible_append]
    refine ⟨hp.mem_centralHistories.2, ?_⟩
    have := hp.admissible
    rwa [historyEndpoint_eq_src] at this
  have hsrcW : src W (t₁ : ℚ) = x := by
    rw [← hsrc, historyEndpoint_eq_src, hW, fullWord, src_append]
  have hadmZ : Admissible ((t₁ : ℤ) : ℚ) W := by rwa [Int.cast_natCast]
  have hmpos : (0 : ℤ) < t₁ := by exact_mod_cast hodd.pos
  obtain ⟨m, hm, hmt₁⟩ :=
    hadmZ.exists_collatzAccel_iterate_src hmpos (by exact_mod_cast hodd)
  rw [Int.cast_natCast] at hm
  replace hmt₁ : collatzAccel^[W.length] m = t₁ := by exact_mod_cast hmt₁
  have hxm : x = m := by
    have := hsrcW.symm.trans hm; exact_mod_cast this
  subst hxm
  have hkap := length_fullWord_add_one_add_le_kappa_mul_log hodd hlow ht hn hp
  rw [← hW, selectedPairSource, hsrc, Rat.cast_intCast] at hkap
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := rfl
  simp only [hcast] at hsmall hkap
  have hle : r + W.length ≤ ⌊(34881 / 10000 : ℝ) * log (((m : ℤ) : ℝ) / t)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  refine ⟨r + W.length, hle, ?_⟩
  rw [Int.toNat_natCast, Function.iterate_add_apply, hmt₁, hreach]

/-! ## The joint count (adapted from `Main/MnInternal.lean`) -/

/-- The exponent comparisons for `2^2^e` with a variable `e` (so that the kernel never
evaluates a power of the form `2^2^353`): if `5 + c + h ≤ 2^e` and `212 + 3h ≤ 2^e`, then
`2^5 · 2^c · 2^h ≤ 2^2^e` and `2^212 · (2^h)^3 ≤ 2^2^e`. -/
theorem two_pow_le_levelConstantOf {c h e : ℕ} (h1 : 5 + c + h ≤ 2 ^ e)
    (h2 : 212 + 3 * h ≤ 2 ^ e) :
    2 ^ 5 * 2 ^ c * 2 ^ h ≤ levelConstantOf e ∧ 2 ^ 212 * (2 ^ h) ^ 3 ≤ levelConstantOf e := by
  rw [levelConstantOf_def, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
  exact ⟨Nat.pow_le_pow_right (by norm_num) h1,
    Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; exact h2)⟩

set_option exponentiation.threshold 512 in
/-- The two exponent inequalities at `covExp = 2^352`, `seedHeight = 2^351`, `e = 353`:
`5 + 2^352 + 2^351 ≤ 2^353` and `212 + 3 · 2^351 ≤ 2^353`. -/
theorem levelExponent_bounds :
    5 + covExp + seedHeight ≤ 2 ^ 353 ∧ 212 + 3 * seedHeight ≤ 2 ^ 353 := by
  rw [covExp_def, seedHeight_def]
  have h8 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 8 ≤ 351 by norm_num)
  rw [show (353 : ℕ) = 2 + 351 from rfl, show (352 : ℕ) = 1 + 351 from rfl, pow_add, pow_add]
  generalize (2 : ℕ) ^ 351 = y at h8 ⊢
  norm_num at h8 ⊢
  constructor <;> omega

/-- The exponent comparisons for `levelConstant = 2^2^353`. -/
theorem two_pow_le_levelConstant :
    2 ^ 5 * 2 ^ covExp * 2 ^ seedHeight ≤ levelConstant ∧
      2 ^ 212 * (2 ^ seedHeight) ^ 3 ≤ levelConstant := by
  rw [levelConstant_eq_levelConstantOf]
  exact two_pow_le_levelConstantOf levelExponent_bounds.1 levelExponent_bounds.2

/-- The seed factor `P = 2^h` with the exponent comparisons in real form, for variables `c`,
`h`, `D` (the kernel never sees a power of the form `2^2^e` here). -/
theorem exists_seedFactor_of {c h D : ℕ} (h1 : 2 ^ 5 * 2 ^ c * 2 ^ h ≤ D)
    (h2 : 2 ^ 212 * (2 ^ h) ^ 3 ≤ D) :
    ∃ P : ℕ, 1 ≤ P ∧ (32 : ℝ) * 2 ^ c * P ≤ D ∧ (2 : ℝ) ^ 212 * (P : ℝ) ^ 3 ≤ D ∧
      P = 2 ^ h := by
  refine ⟨2 ^ h, Nat.one_le_two_pow, ?_, ?_, rfl⟩
  · have h1' : ((2 ^ 5 * 2 ^ c * 2 ^ h : ℕ) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h1'
    norm_num at h1' ⊢
    exact h1'
  · have h2' : ((2 ^ 212 * (2 ^ h) ^ 3 : ℕ) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h2'
    exact_mod_cast h2'

/-- The seed factor `P = 2^seedHeight` of the joint count: `1 ≤ P`,
`32 · 2^covExp · P ≤ D_A` and `2^212 · P^3 ≤ D_A`. -/
theorem exists_levelSeedFactor :
    ∃ P : ℕ, 1 ≤ P ∧ (32 : ℝ) * 2 ^ covExp * P ≤ levelConstant ∧
      (2 : ℝ) ^ 212 * (P : ℝ) ^ 3 ≤ levelConstant ∧ P = 2 ^ seedHeight :=
  exists_seedFactor_of two_pow_le_levelConstant.1 two_pow_le_levelConstant.2

open Real in
/-- **Parametric joint count.** r-step analogue of `div_rpow_mul_towerConstant_le_ncard_reach`
(`Main/MnInternal.lean`) for a seed of log-height `H` and step bound `R`, with any denominator
`D ≥ 2^5 2^c 2^H` and `D ≥ 2^212 (2^H)^3`, where `c ≥ covExp` and `3·10^10 R ≤ 693 c`; the
counted set is copied from there verbatim. -/
theorem div_rpow_mul_le_ncard_reach_of_goodSeedRP {H R c t M Dn : ℕ} (ht3 : ¬ 3 ∣ t)
    (hc : covExp ≤ c) (hcR : 30000000000 * R ≤ 693 * c)
    (hD1 : 2 ^ 5 * 2 ^ c * 2 ^ H ≤ Dn) (hD2 : 2 ^ 212 * (2 ^ H) ^ 3 ≤ Dn)
    (hM : GoodSeedRP H R t M) {X : ℝ} (hX : (Dn : ℝ) * t ≤ X) :
    X / ((t : ℝ) ^ (targetExp : ℝ) * Dn) ≤
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.ncard : ℝ) := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact ht3 (dvd_zero 3))
  obtain ⟨P, hP1, hD1R, hD2R, hPdef⟩ := exists_seedFactor_of hD1 hD2
  obtain ⟨r, hr, k, hacc, hcol, hkr⟩ := hM.reach
  have h16 : targetFloor ≤ M := by
    have hlow := hM.lower
    rw [seedShift_def] at hlow
    rw [targetFloor_def]
    generalize scale 0 = b at hlow ⊢
    have h2 : 16 ^ b = 2 ^ (4 * b) := by rw [pow_mul]; norm_num
    rw [h2]
    exact (Nat.le_mul_of_pos_right _ ht).trans hlow.le
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM.odd.pos
  have hupper : M < P * t := by rw [hPdef]; exact hM.upper
  have hupperR : (M : ℝ) < P * t := by exact_mod_cast hupper
  have hP1R : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hC : (0 : ℝ) ≤ 2 ^ c := by positivity
  generalize (Dn : ℝ) = D at hX hD1R hD2R ⊢
  set Z : ℝ := X / 32 with hZdef
  have hZge : (2 : ℝ) ^ c * (M : ℝ) ≤ Z := by
    rw [hZdef, le_div_iff₀ (by norm_num)]
    generalize (2 : ℝ) ^ c = C at hD1R hC ⊢
    calc C * M * 32 ≤ C * (P * t) * 32 := by gcongr
      _ = (32 * C * P) * t := by ring
      _ ≤ D * t := by gcongr
      _ ≤ X := hX
  have hZcov : (2 : ℝ) ^ covExp * (M : ℝ) ≤ Z :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) hMpos.le) hZge
  have hX0 : 0 < X := by
    have h32 : (32 : ℝ) ≤ 32 * 2 ^ c * P := by
      have hC1 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ c = C at hC1 ⊢
      nlinarith
    nlinarith
  obtain ⟨j, hj, hZ⟩ := exists_isAdmissibleScale_of_goodSeed hM.odd h16 hZcov
  have hZpos : 0 < Z := hZ.pos
  set S := sources j Z (M : ℚ) with hSdef
  have hU := lt_unweightedMass_of_goodSeed hM.odd h16 hM.not_syrPeriodic
    hM.lt_weightedCentralSum hj hZ
  have hch := mul_unweightedMass_le_of_odd hM.odd h16 hM.not_syrPeriodic hZ
  have hcount : X / ((t : ℝ) ^ (targetExp : ℝ) * D) ≤ (S.ncard : ℝ) := by
    have hκ : (targetExp : ℝ) = 25 / 11 := targetExp_cast
    set κ : ℝ := (targetExp : ℝ) with hκdef
    set e : ℝ := (M : ℝ) ^ (-κ) with he
    have hsplit : (M : ℝ) ^ (1 - κ) = M * e := by
      rw [he, sub_eq_add_neg, rpow_add hMpos, rpow_one]
    rw [hsplit] at hU
    have h1 : M * ((2 : ℝ) ^ (-(countExp : ℤ)) * e * Z) ≤ M * (S.ncard : ℝ) := by
      calc M * ((2 : ℝ) ^ (-(countExp : ℤ)) * e * Z)
          = Z * ((2 : ℝ) ^ (-(countExp : ℤ)) * (M * e)) := by ring
        _ ≤ Z * unweightedMass j Z M := mul_le_mul_of_nonneg_left hU.le hZpos.le
        _ ≤ M * S.ncard := hch
    have h2 : (2 : ℝ) ^ (-(countExp : ℤ)) * e * Z ≤ S.ncard := le_of_mul_le_mul_left h1 hMpos
    rw [countExp_def] at h2
    have hPt : (0 : ℝ) < P * t := by positivity
    set A : ℝ := ((P : ℝ) * t) ^ κ with hAdef
    have hA : 0 < A := rpow_pos_of_pos hPt _
    have hAe : A⁻¹ ≤ e := by
      rw [hAdef, ← rpow_neg hPt.le]
      exact rpow_le_rpow_of_nonpos hMpos hupperR.le (by rw [hκ]; norm_num)
    have hPκ : (P : ℝ) ^ κ ≤ (P : ℝ) ^ (3 : ℕ) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hP1R (by rw [hκ]; norm_num)
    have htκ : 0 ≤ (t : ℝ) ^ κ := by positivity
    have hden : (2 : ℝ) ^ 212 * A ≤ (t : ℝ) ^ κ * D := by
      rw [hAdef, mul_rpow (by positivity) (by positivity)]
      calc (2 : ℝ) ^ 212 * ((P : ℝ) ^ κ * (t : ℝ) ^ κ)
          ≤ (2 : ℝ) ^ 212 * ((P : ℝ) ^ 3 * (t : ℝ) ^ κ) := by gcongr
        _ = (t : ℝ) ^ κ * ((2 : ℝ) ^ 212 * (P : ℝ) ^ 3) := by ring
        _ ≤ (t : ℝ) ^ κ * D := by gcongr
    calc X / ((t : ℝ) ^ κ * D) ≤ X / ((2 : ℝ) ^ 212 * A) :=
          div_le_div_of_nonneg_left hX0.le (by positivity) hden
      _ = (2 : ℝ) ^ (-((207 : ℕ) : ℤ)) * A⁻¹ * Z := by
          rw [hZdef, zpow_neg, zpow_natCast]
          field_simp
          ring
      _ ≤ (2 : ℝ) ^ (-((207 : ℕ) : ℤ)) * e * Z := by gcongr
      _ ≤ S.ncard := h2
  have hwin : ∀ x ∈ S, Z ≤ (x : ℝ) ∧ (x : ℝ) < 32 * Z := fun x hx => by
    have := sources_subset_Ico_of_odd (t := (M : ℤ)) (by exact_mod_cast hM.odd)
      (by exact_mod_cast h16) (by simpa only [Int.cast_natCast] using hZ)
      ⟨x, by simpa only [Int.cast_natCast] using hx, rfl⟩
    exact this
  have hposodd : ∀ x ∈ S, 0 < x ∧ Odd x := fun x hx =>
    pos_odd_of_mem_sources_of_pos_odd (t₁ := (M : ℤ)) (by exact_mod_cast hM.odd.pos)
      (by exact_mod_cast hM.odd) (by exact_mod_cast hx)
  have hsub : Int.toNat '' S ⊆ {n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hlo, hhi⟩ := hwin x hx
    obtain ⟨hxpos, hxodd⟩ := hposodd x hx
    have hbig : (2 : ℝ) ^ c * M ≤ (x : ℝ) := hZge.trans hlo
    have hx' : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hxpos.le
    have hcast : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
      rw [← Int.cast_natCast, hx']
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hcast, hZdef] at *; linarith
    · rw [← hx'] at hxodd; exact_mod_cast hxodd
    · rw [hcast]
      exact collatzWithin_of_mem_sources_of_reach ht hM.odd hM.lower hcR hr hcol hkr hj hx hbig
    · rw [hcast]
      exact collatzAccelWithin_of_mem_sources_of_reach ht hM.odd hM.lower hcR hr hacc hj hx hbig
  have hinj : Set.InjOn Int.toNat S := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := (hposodd a ha).1.le
    have hb0 : 0 ≤ b := (hposodd b hb).1.le
    simpa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] using
      congrArg (fun k : ℕ => (k : ℤ)) hab
  have hfin : {n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.Finite := by
    refine (Set.finite_Iio ⌈X⌉₊).subset fun k hk => ?_
    exact Set.mem_Iio.2 (Nat.lt_ceil.2 hk.2.1)
  rw [← hinj.ncard_image] at hcount
  exact hcount.trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin)

open Real in
/-- r-step analogue of `div_rpow_mul_towerConstant_le_ncard_reach` (`Main/MnInternal.lean`),
with the tower constant replaced by `levelConstant = 2^2^353`; the counted set is copied from
there verbatim. -/
theorem div_rpow_mul_levelConstant_le_ncard_reach {t M : ℕ} (ht3 : ¬ 3 ∣ t)
    (hM : GoodSeedR t M) {X : ℝ} (hX : (levelConstant : ℝ) * t ≤ X) :
    X / ((t : ℝ) ^ (targetExp : ℝ) * levelConstant) ≤
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.ncard : ℝ) :=
  div_rpow_mul_le_ncard_reach_of_goodSeedRP ht3 le_rfl covExp_stepBound
    two_pow_le_levelConstant.1 two_pow_le_levelConstant.2 hM.toP hX

open Real in
/-- The parametric joint count with `D = 2^2^e`, for `5 + c + H ≤ 2^e` and `212 + 3H ≤ 2^e`. -/
theorem div_rpow_mul_levelConstantOf_le_ncard_reach {H R c e t M : ℕ} (ht3 : ¬ 3 ∣ t)
    (hc : covExp ≤ c) (hcR : 30000000000 * R ≤ 693 * c) (he1 : 5 + c + H ≤ 2 ^ e)
    (he2 : 212 + 3 * H ≤ 2 ^ e) (hM : GoodSeedRP H R t M) {X : ℝ}
    (hX : (levelConstantOf e : ℝ) * t ≤ X) :
    X / ((t : ℝ) ^ (targetExp : ℝ) * levelConstantOf e) ≤
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.ncard : ℝ) :=
  div_rpow_mul_le_ncard_reach_of_goodSeedRP ht3 hc hcR (two_pow_le_levelConstantOf he1 he2).1
    (two_pow_le_levelConstantOf he1 he2).2 hM hX

/-! ## The endpoint form and `t = 1` (adapted from `EndpointTower.lean`, `MainJoint.lean`) -/

theorem levelConstant_pos : 0 < levelConstant := by
  rw [levelConstant_eq_levelConstantOf, levelConstantOf_def]
  positivity

/-- Endpoint form of `div_rpow_mul_le_ncard_reach_of_goodSeedRP`: for every `N`, at least
`⌊N / (t ^ κ_t D)⌋₊` of the odd `n < N` reach `t` within `⌊(1046/100) log(n/t)⌋₊` Collatz
steps and `t / 2^{v₂(t)}` within `⌊(34881/10000) log(n/t)⌋₊` accelerated steps. -/
theorem div_le_card_reach_of_goodSeedRP {H R c t M D : ℕ} (ht : ¬ 3 ∣ t) (hc : covExp ≤ c)
    (hcR : 30000000000 * R ≤ 693 * c) (hD1 : 2 ^ 5 * 2 ^ c * 2 ^ H ≤ D)
    (hD2 : 2 ^ 212 * (2 ^ H) ^ 3 ≤ D) (hM : GoodSeedRP H R t M) (N : ℕ) :
    ⌊(N : ℝ) / ((t : ℝ) ^ (targetExp : ℝ) * D)⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(1046 / 100 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊} := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact ht (dvd_zero 3))
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hD : (0 : ℝ) < D := by
    have : 0 < D := lt_of_lt_of_le (by positivity) hD2
    exact_mod_cast this
  have htκ : (t : ℝ) ≤ (t : ℝ) ^ (targetExp : ℝ) := by
    calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (t : ℝ) ^ (targetExp : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le htR (by rw [targetExp_cast]; norm_num)
  have hd : (0 : ℝ) < (t : ℝ) ^ (targetExp : ℝ) * D := by
    have : (0 : ℝ) < (t : ℝ) ^ (targetExp : ℝ) := by linarith
    positivity
  rcases lt_or_ge N (D * t) with hN | hN
  · refine (Nat.floor_eq_zero.2 ?_).trans_le (Nat.zero_le _)
    rw [div_lt_one hd]
    have hN' : (N : ℝ) < D * t := by exact_mod_cast hN
    calc (N : ℝ) < D * t := hN'
      _ ≤ D * (t : ℝ) ^ (targetExp : ℝ) := mul_le_mul_of_nonneg_left htκ hD.le
      _ = _ := mul_comm _ _
  have hM' := div_rpow_mul_le_ncard_reach_of_goodSeedRP ht hc hcR hD1 hD2 hM (X := N)
    (by exact_mod_cast hN)
  have hle : ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < N ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.ncard : ℝ) ≤
      (#{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(1046 / 100 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊} : ℝ) := by
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun n hn => count_superset t N ?_)
      (Finset.finite_toSet _))
    obtain ⟨h1, hn, h2⟩ := hn
    exact ⟨h1, by exact_mod_cast hn, h2⟩
  exact Nat.floor_le_of_le (hM'.trans hle)

/-- Endpoint form of `div_rpow_mul_levelConstant_le_ncard_reach` (the case
`D = levelConstant = 2^2^353`). -/
theorem div_le_card_reach_of_goodSeedR {t M : ℕ} (ht : ¬ 3 ∣ t) (hM : GoodSeedR t M)
    (N : ℕ) :
    ⌊(N : ℝ) / ((t : ℝ) ^ (targetExp : ℝ) * levelConstant)⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(1046 / 100 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊} :=
  div_le_card_reach_of_goodSeedRP ht le_rfl covExp_stepBound two_pow_le_levelConstant.1
    two_pow_le_levelConstant.2 hM.toP N

theorem levelConstantOf_pos (e : ℕ) : 0 < levelConstantOf e := by
  rw [levelConstantOf_def]
  positivity

/-- `((1 / 2^2^e : ℚ) : ℝ) = 1 / levelConstantOf e`, for a variable exponent `e`. -/
theorem ratCast_one_div_two_pow_two_pow (e : ℕ) :
    (((1 : ℚ) / 2 ^ 2 ^ e : ℚ) : ℝ) = 1 / ((levelConstantOf e : ℕ) : ℝ) := by
  rw [levelConstantOf_def, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The real image of `levelDensity` is `1 / levelConstant`. -/
theorem levelDensity_cast : (levelDensity : ℝ) = 1 / (levelConstant : ℝ) := by
  rw [levelConstant_eq_levelConstantOf]
  exact ratCast_one_div_two_pow_two_pow 353

/-- The natural-number floor of a rational number equals that of its real image. -/
private theorem lvNatFloor_ratCast_real (q : ℚ) : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

/-- **(T1)** An `r`-step `1`-good seed gives the challenge's joint `t = 1` count (set copied
verbatim from `positive_density_collatz_and_collatzAccel_reaches_one` in `Challenge/Basic.lean`)
with density `1 / 2^2^353`. -/
theorem density_of_goodSeedR_one {M : ℕ} (hM : GoodSeedR 1 M) (N : ℕ) :
    ⌊levelDensity * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have h := div_le_card_reach_of_goodSeedR (t := 1) (by norm_num) hM N
  have hv : padicValNat 2 1 = 0 := by simp
  simp only [Nat.cast_one, Real.one_rpow, one_mul, div_one, hv, pow_zero, Nat.div_one] at h
  have h1046 : (1046 / 100 : ℝ) = 10.46 := by norm_num
  have h3488 : (34881 / 10000 : ℝ) = 3.4881 := by norm_num
  rw [h1046, h3488] at h
  have hmul : (levelDensity : ℝ) * N = N / (levelConstant : ℝ) := by
    rw [levelDensity_cast]; ring
  rw [← lvNatFloor_ratCast_real, Rat.cast_mul, Rat.cast_natCast, hmul]
  exact h

/-- **Parametric (T1).** An `r`-step `1`-good seed of log-height `H` and step bound `R` gives the
challenge's joint `t = 1` count with density `1 / 2^2^e`, whenever `5 + c + H ≤ 2^e` and
`212 + 3H ≤ 2^e` for some `c ≥ covExp` with `3·10^10 R ≤ 693 c`. -/
theorem density_of_goodSeedRP_one {H R c e M : ℕ} (hc : covExp ≤ c)
    (hcR : 30000000000 * R ≤ 693 * c) (he1 : 5 + c + H ≤ 2 ^ e) (he2 : 212 + 3 * H ≤ 2 ^ e)
    (hM : GoodSeedRP H R 1 M) (N : ℕ) :
    ⌊levelDensityOf e * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have h := div_le_card_reach_of_goodSeedRP (t := 1) (by norm_num) hc hcR
    (two_pow_le_levelConstantOf he1 he2).1 (two_pow_le_levelConstantOf he1 he2).2 hM N
  have hv : padicValNat 2 1 = 0 := by simp
  simp only [Nat.cast_one, Real.one_rpow, one_mul, div_one, hv, pow_zero, Nat.div_one] at h
  have h1046 : (1046 / 100 : ℝ) = 10.46 := by norm_num
  have h3488 : (34881 / 10000 : ℝ) = 3.4881 := by norm_num
  rw [h1046, h3488] at h
  have hmul : (levelDensityOf e : ℝ) * N = N / (levelConstantOf e : ℝ) := by
    rw [levelDensityOf, ratCast_one_div_two_pow_two_pow]; ring
  rw [← lvNatFloor_ratCast_real, Rat.cast_mul, Rat.cast_natCast, hmul]
  exact h

end CollatzPosDens.Level
