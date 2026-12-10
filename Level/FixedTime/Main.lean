module

public import Level.FixedTime.Clock
public import Level.FixedTime.Seed
public import Level.Param

/-!
# Fixed binary time: assembly

* `count_of_seed`: for a good schedule and a seed `t` (odd,
  `t ≥ 2^10`, not `T`-periodic, `Z_0(t) ≥ 0.8763`, reaching `1` in `r` Syracuse and `k` Collatz
  steps with `2^k ≤ 8^r t`), every real `Y ≥ 2^{c+3} t` has at least
  `2^{-200} t^{-25/11} Y` odd `n < Y` within both clocks.
  Chain: (T4) at `X = Y/4` → `J ≥ 1`; (F3) `Z_J ≥ Z_0 - ∑_{j<J} E_j`; (T1); `budget`; (T2) census;
  (T3) clocks for every source.
* `density_of_seed`: count → density `1/2^2^e` when `5 + c + H ≤ 2^e`, `212 + 3H ≤ 2^e`
  (the hypotheses of `density_of_goodSeedRP_one`, so `exponent_bounds_of_le` applies).
* `density_of_formAq`: `FormAq σ.q H R` → density (the class `y₀` of `exists_Z0fun_ge`).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

namespace Sched

variable {σ : Sched}

/-- The counted set of the challenge, below a real bound. -/
def ClockSet (Y : ℝ) : Set ℕ :=
  {n : ℕ | (n : ℝ) < Y ∧ Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
    ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊}

/-- Every terminal source is in the clock set (T3 + the seed). -/
theorem src_mem_clockSet (hσ : σ.Good) {t r k c : ℕ} (hodd : Odd t) (ht : 2 ^ 10 ≤ t)
    (hr : collatzAccel^[r] t = 1) (hk : collatz^[k] t = 1) (hkr : 2 ^ k ≤ 8 ^ r * t)
    (hc : (3 * r + 2 : ℝ) ≤ c / 128) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) (hXc : (2 : ℝ) ^ c * t ≤ X * (1 - 2 / t))
    {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    ((pairSrc p t).num).toNat ∈ ClockSet (4 * X) := by
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  obtain ⟨s, hs1, hs⟩ := exists_pairSrc_eq ht1 hp
  have hnum : (pairSrc p t).num = (s : ℤ) := by rw [hs]; exact Rat.num_natCast s
  have hsn : ((pairSrc p t).num).toNat = s := by rw [hnum]; simp
  rw [hsn]
  obtain ⟨hwin1, hwin2⟩ := pair_window hσ ht hJ hX hp
  obtain ⟨hval, hlast, hθ0, hθ1, Δ, hΔ, hΔs⟩ := pair_clockData hσ ht hJ hX hp
  rw [hnum] at hwin1 hwin2 hΔs
  push_cast at hwin1 hwin2 hΔs
  set u := p.1 ++ p.2 with hu
  have hsrc : bsrc u t = s := hs
  -- the exact identity
  have hid : (s : ℝ) * 3 ^ ones u = (t - boff u) * 2 ^ u.length := by
    have haff := affine_identity u (t : ℚ)
    rw [hsrc] at haff
    have h := congrArg (fun x : ℚ => (x : ℝ)) haff
    push_cast at h
    have hb : (bwt u : ℝ) = 3 ^ ones u / 2 ^ u.length := by simp only [bwt]; push_cast; ring
    rw [hb] at h
    field_simp at h
    linarith
  have hst : (2 : ℝ) ^ c * t ≤ s := hXc.trans hwin1
  obtain ⟨hD, hLD⟩ := clock_real ht hθ0 hθ1 hid hΔ hΔs hst hkr hc
  refine ⟨hwin2, odd_of_bsrc ht1 hlast hsrc, ⟨u.length + ones u + k, ?_, ?_⟩,
    ⟨ones u + r, ?_, ?_⟩⟩
  · exact Nat.le_floor (by push_cast at hLD ⊢; linarith)
  · rw [add_comm, Function.iterate_add_apply, collatz_iterate_of_bsrc ht1 hsrc, hk]
  · exact Nat.le_floor (by push_cast at hD ⊢; linarith)
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_of_bsrc hodd hlast hsrc, hr]

/-- **The count for a seed**. -/
theorem count_of_seed (hσ : σ.Good) {t r k c : ℕ} (hodd : Odd t) (ht : 2 ^ 10 ≤ t)
    (hper : ¬ TPeriodic t) (hZ : (8763 / 10000 : ℝ) ≤ σ.Z 0 t) (hr : collatzAccel^[r] t = 1)
    (hk : collatz^[k] t = 1) (hkr : 2 ^ k ≤ 8 ^ r * t) (hc1 : σ.aR 1 ≤ c + 1)
    (hc2 : (3 * r + 2 : ℝ) ≤ c / 128) {Y : ℝ} (hY : (2 : ℝ) ^ (c + 3) * t ≤ Y) :
    2 ^ (-200 : ℤ) * (t : ℝ) ^ (-(25 / 11 : ℝ)) * Y ≤ ((ClockSet Y).ncard : ℝ) := by
  classical
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  set X := Y / 4 with hXdef
  have hXc1 : (t : ℝ) * 2 ^ (c + 1) ≤ X := by
    have e : (2 : ℝ) ^ (c + 3) = 2 ^ (c + 1) * 4 := by ring
    rw [e] at hY
    rw [hXdef, le_div_iff₀ (by norm_num)]
    linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) hXc1
  have h2a : (2 : ℝ) ^ σ.aR 1 ≤ 2 ^ (c + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc1
    rwa [show ((c : ℝ) + 1) = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
  obtain ⟨J, hJ, hX⟩ := exists_reachable hσ ht1
    ((mul_le_mul_of_nonneg_left h2a ht0.le).trans hXc1)
  -- the window `X(1 - 2/t) ≥ X/2`
  have hhalf : X / 2 ≤ X * (1 - 2 / t) := by
    have h2t : 2 / (t : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
    have := mul_le_mul_of_nonneg_left h2t hX0
    have e : X * (1 - 2 / t) = X - X * (2 / t) := by ring
    rw [e]
    linarith
  have hXc : (2 : ℝ) ^ c * t ≤ X * (1 - 2 / t) := by
    rw [pow_succ] at hXc1
    linarith
  -- (F3) + (T1) + budget: `Z^term ≥ 2^{-10}`
  have hZJ := Z_ge hσ ht J
  have hT := abs_Zterm_sub_Z_le hσ ht hJ hX
  have hB := hσ.budget J hJ
  have hZt : (2 : ℝ) ^ (-10 : ℤ) ≤ σ.Zterm J X t := by
    have := neg_abs_le (σ.Zterm J X t - σ.Z J t)
    generalize (2 : ℝ) ^ (-10 : ℤ) = c0 at hB ⊢
    linarith
  -- (T2) census
  have hcen := Zterm_le_census hσ ht hper hJ hX
  rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num] at hZt
  rw [show (2 : ℝ) ^ (-32 : ℤ) = 1 / 2 ^ 32 by norm_num] at hcen
  set P := (t : ℝ) ^ (14 / 11 : ℝ) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos ht0 _
  set β := σ.betaTerm J X t with hβdef
  have hβP : 1 / 2 ^ 188 ≤ β * P := by
    have : (1 : ℝ) / 2048 ≤ 2 ^ 177 * (β * P) := by
      have e : (2 : ℝ) ^ 177 * P * β = 2 ^ 177 * (β * P) := by ring
      rw [← e]
      norm_num at hZt hcen ⊢
      linarith
    have e : (2 : ℝ) ^ 188 = 2048 * 2 ^ 177 := by norm_num
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have hcard := card_src_ge hσ ht hper hJ hX
  have ht25 : (t : ℝ) ^ (-(25 / 11 : ℝ)) = (P * t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, show (25 / 11 : ℝ) = 14 / 11 + 1 by norm_num,
      Real.rpow_add ht0, Real.rpow_one]
  have hK : 0 ≤ Y * (P * t)⁻¹ := by
    have : 0 ≤ Y := by rw [hXdef] at hX0; linarith
    positivity
  have hβt : β / t = (β * P) * (P * t)⁻¹ := by field_simp
  -- the sources lie in the clock set
  set F := (σ.termPairs J X t).image fun p => (pairSrc p t).num with hF
  have hsub : ∀ z ∈ F, z.toNat ∈ ClockSet Y ∧ 1 ≤ z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    refine ⟨?_, ?_⟩
    · have := src_mem_clockSet hσ hodd ht hr hk hkr hc2 hJ hX hXc hp
      rwa [show 4 * X = Y by rw [hXdef]; ring] at this
    · obtain ⟨s, hs1, hs⟩ := exists_pairSrc_eq ht1 hp
      rw [hs, Rat.num_natCast]
      exact_mod_cast hs1
  have hinj : Set.InjOn Int.toNat (F : Set ℤ) := fun a ha b hb h => by
    have := (hsub a ha).2
    have := (hsub b hb).2
    omega
  have hfin : (ClockSet Y).Finite :=
    (Set.finite_lt_nat ⌈Y⌉₊).subset fun n hn => Nat.lt_ceil.2 hn.1
  have hnat : F.card ≤ (ClockSet Y).ncard := by
    rw [← card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun n hn => ?_) hfin
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hn)
    exact (hsub z hz).1
  calc 2 ^ (-200 : ℤ) * (t : ℝ) ^ (-(25 / 11 : ℝ)) * Y
      = (1 / 2 ^ 200) * (Y * (P * t)⁻¹) := by
        rw [ht25, show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]; ring
    _ ≤ (1 / 8) * (1 / 2 ^ 188) * (Y * (P * t)⁻¹) :=
        mul_le_mul_of_nonneg_right (by norm_num) hK
    _ ≤ (1 / 8) * (β * P) * (Y * (P * t)⁻¹) := by gcongr
    _ = Y / 8 * (β / t) := by rw [hβt]; ring
    _ ≤ X * (1 - 2 / t) * (β / t) := by
        refine mul_le_mul_of_nonneg_right (by linarith [hhalf, hXdef]) ?_
        rw [hβt]
        exact mul_nonneg (le_trans (by positivity) hβP) (by positivity)
    _ = X * (1 - 2 / t) * β / t := by ring
    _ ≤ (F.card : ℝ) := hcard
    _ ≤ ((ClockSet Y).ncard : ℝ) := by exact_mod_cast hnat

/-- **Count → density.** -/
theorem density_of_seed (hσ : σ.Good) {H c e M r : ℕ} (hodd : Odd M) (hlow : 2 ^ 66176 < M)
    (hup : M < 2 ^ H) (hr : collatzAccel^[r] M = 1) (hZ : (8763 / 10000 : ℝ) ≤ σ.Z 0 M)
    (hc1 : σ.aR 1 ≤ c + 1) (hc2 : (3 * r + 2 : ℝ) ≤ c / 128) (he1 : 5 + c + H ≤ 2 ^ e)
    (he2 : 212 + 3 * H ≤ 2 ^ e) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ e : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  classical
  have hM10 : 2 ^ 10 ≤ M :=
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hlow).le
  have hper : ¬ TPeriodic M :=
    not_tPeriodic_of_collatzAccel hodd (lt_of_lt_of_le (by norm_num) hM10) hr
  obtain ⟨k, hk, hkr⟩ := collatz_iterate_of_collatzAccel_iterate hodd hr
  rw [mul_one] at hkr
  set D : ℝ := 2 ^ 2 ^ e with hDdef
  have hD : 0 < D := by positivity
  have hcastq : (((1 / 2 ^ 2 ^ e : ℚ) * N : ℚ) : ℝ) = N / D := by
    rw [hDdef]; push_cast; ring
  have hfl : ⌊(1 / 2 ^ 2 ^ e : ℚ) * N⌋₊ = ⌊(N : ℝ) / D⌋₊ := by
    rw [← hcastq, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]
  rw [hfl]
  rcases lt_or_ge (N : ℝ) D with hN | hN
  · exact (Nat.floor_eq_zero.2 (by rw [div_lt_one hD]; exact hN)).trans_le (Nat.zero_le _)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hodd.pos
  have hMH : (M : ℝ) ≤ 2 ^ H := by exact_mod_cast hup.le
  have hY : (2 : ℝ) ^ (c + 3) * M ≤ N := by
    calc (2 : ℝ) ^ (c + 3) * M ≤ 2 ^ (c + 3) * 2 ^ H := by gcongr
      _ = 2 ^ (c + 3 + H) := by rw [pow_add (2 : ℝ) (c + 3) H]
      _ ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ N := hN
  have hcount := count_of_seed hσ hodd hM10 hper hZ hr hk hkr hc1 hc2 hY
  set A := (M : ℝ) ^ (25 / 11 : ℝ) with hAdef
  have hA : 0 < A := Real.rpow_pos_of_pos hM0 _
  have hMA : A ≤ (2 : ℝ) ^ (3 * H) := by
    calc A ≤ (M : ℝ) ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hodd.pos) (by norm_num)
      _ = (M : ℝ) ^ 3 := Real.rpow_natCast _ _
      _ ≤ ((2 : ℝ) ^ H) ^ 3 := pow_le_pow_left₀ hM0.le hMH 3
      _ = 2 ^ (3 * H) := by rw [← pow_mul, mul_comm]
  have hDA : 2 ^ 200 * A ≤ D := by
    calc 2 ^ 200 * A ≤ 2 ^ 200 * 2 ^ (3 * H) := by gcongr
      _ = 2 ^ (200 + 3 * H) := by rw [pow_add]
      _ ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
  have hset : ClockSet (N : ℝ) = ((range N).filter fun n => Odd n ∧
      ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊ : Finset ℕ) := by
    ext n
    simp [ClockSet, Nat.cast_lt]
  rw [hset, Set.ncard_coe_finset] at hcount
  refine Nat.floor_le_of_le (le_trans ?_ hcount)
  calc (N : ℝ) / D ≤ N / (2 ^ 200 * A) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hDA
    _ = 2 ^ (-200 : ℤ) * (M : ℝ) ^ (-(25 / 11 : ℝ)) * N := by
        rw [Real.rpow_neg hM0.le, ← hAdef, show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]
        field_simp

/-- **Form A at the schedule's conductor → density.** -/
theorem density_of_formAq (hσ : σ.Good) {H R c e : ℕ} (hA : FormAq σ.q H R)
    (hc1 : σ.aR 1 ≤ c + 1) (hc2 : (3 * R + 2 : ℝ) ≤ c / 128) (he1 : 5 + c + H ≤ 2 ^ e)
    (he2 : 212 + 3 * H ≤ 2 ^ e) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ e : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  obtain ⟨y₀, hy₀⟩ := exists_Z0fun_ge hσ
  obtain ⟨M, r, hodd, hlow, hup, hrR, hreach, hres⟩ := hA y₀
  have hZ : (8763 / 10000 : ℝ) ≤ σ.Z 0 M := by
    rw [Z_zero_eq hσ M, hres]
    exact hy₀
  have hc2' : (3 * r + 2 : ℝ) ≤ c / 128 := by
    have : (r : ℝ) ≤ R := by exact_mod_cast hrR
    linarith
  exact density_of_seed hσ hodd hlow hup hreach hZ hc1 hc2' he1 he2 N

end Sched

end CollatzPosDens.Level.FixedTime
