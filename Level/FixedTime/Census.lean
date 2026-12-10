module

public import Level.FixedTime.Terminal
public import CollatzPosDens.Terminal.ULower

/-!
# Fixed binary time: the census and Lemma T (T2)

* `census_generic` (Lau Prop. 6.12 at window ratio 5 with Lemma 6.13 and the (6.13) choice
  `n = countLevel t`, `B = countHeight t`): for distinct integer sources in `[X', 5X')`,
  `X' ≥ 3^k`, weights `0 ≤ ω ≤ t/X'`,
  `∑ ω_p ∑_i 4^{-i} ρ_k([4^i s_p + (4^i-1)/3]) ≤ 2^{177} t^{14/11} ∑ ω_p + 2^{-32}`.
  Reuses upstream `refDensity_le_clipDensity_add_clipRemainder`, `clipDensity_le_half`,
  `clipRemainder_nonneg`, `residueAvg_clipRemainder_le`, `mxGateLevel_le_countLevel`,
  `countAllowance_lt` (constant `44 ≥ 20/3`) and `countHeight_lt`.
* Lifts (Lau §6.5): `liftWord v i` inserts `2i` zeros before the final `1`;
  `exists_reduce` writes every terminal word as a lift of one with overshoot `< 2`;
  `bsrc_liftWord`, `bwt_liftWord`, `bvalid_liftWord_iff`.
* `termPairs`, `betaTerm` (`β^term`), `pairSrc`; and (T2): `Zterm_le_census`, `injOn_pairSrc`,
  the window `pair_window`, the clock data `pair_clockData`, and `card_src_ge`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- `∑_{i ≥ 0} 4^{-i} = 4/3`. -/
theorem census_tsum_inv_four_pow : ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ = 4 / 3 := by
  simp_rw [← inv_pow]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- If `ρ_k ≤ c + δ` pointwise with `δ ≥ 0`, the damped series of `ρ_k` is at most
`c · (4/3)` plus the damped series of `δ` (as upstream `clipCensus_tsum_le`). -/
theorem census_tsum_le {k : ℕ} {c : ℝ} {δ : ResidueGroup k → ℝ} (hδ : 0 ≤ δ)
    (hρ : ∀ y, refDensity k y ≤ c + δ y) (z : ℕ → ResidueGroup k) :
    ∑' i, ((4 : ℝ) ^ i)⁻¹ * refDensity k (z i) ≤
      c * (4 / 3) + ∑' i, ((4 : ℝ) ^ i)⁻¹ * δ (z i) := by
  have hsδ : Summable fun i => ((4 : ℝ) ^ i)⁻¹ * δ (z i) :=
    summable_inv_four_pow_mul_of_le (fun _ => hδ _)
      fun i => Finset.single_le_sum (fun y _ => hδ y) (Finset.mem_univ (z i))
  have hsc : Summable fun i : ℕ => ((4 : ℝ) ^ i)⁻¹ * c := by
    simp_rw [← inv_pow]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)).mul_right c
  calc ∑' i, ((4 : ℝ) ^ i)⁻¹ * refDensity k (z i)
      ≤ ∑' i, (((4 : ℝ) ^ i)⁻¹ * c + ((4 : ℝ) ^ i)⁻¹ * δ (z i)) :=
        (summable_inv_four_pow_mul_of_le (fun _ => refDensity_nonneg _ _)
          fun i => Finset.single_le_sum (fun y _ => refDensity_nonneg k y)
            (Finset.mem_univ (z i))).tsum_le_tsum (fun i => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hρ _) (by positivity)) (hsc.add hsδ)
    _ = c * (4 / 3) + ∑' i, ((4 : ℝ) ^ i)⁻¹ * δ (z i) := by
        rw [hsc.tsum_add hsδ, tsum_mul_right, census_tsum_inv_four_pow, mul_comm]

/-- Slices to the damped total (as upstream `clipCensus_sum_mul_tsum_le`, weights nonnegative
on `P` only). -/
theorem census_sum_mul_tsum_le {ι G : Type*} [Finite G] {P : Finset ι}
    {ω : ι → ℝ} {δ : G → ℝ} {z : ℕ → ι → G} {C : ℝ} (hω : ∀ p ∈ P, 0 ≤ ω p) (hδ : 0 ≤ δ)
    (hi : ∀ i, ∑ p ∈ P, ω p * δ (z i p) ≤ C) :
    ∑ p ∈ P, ω p * ∑' i, ((4 : ℝ) ^ i)⁻¹ * δ (z i p) ≤ 4 / 3 * C := by
  have := Fintype.ofFinite G
  have hsδ : ∀ p, Summable fun i => ((4 : ℝ) ^ i)⁻¹ * δ (z i p) := fun p =>
    summable_inv_four_pow_mul_of_le (fun _ => hδ _)
      fun i => Finset.single_le_sum (fun y _ => hδ y) (Finset.mem_univ (z i p))
  have hP : ∀ i, 0 ≤ ∑ p ∈ P, ω p * δ (z i p) := fun i =>
    Finset.sum_nonneg fun p hp => mul_nonneg (hω p hp) (hδ _)
  have hsC : Summable fun i : ℕ => ((4 : ℝ) ^ i)⁻¹ * C :=
    summable_inv_four_pow_mul_of_le (fun _ => (hP 0).trans (hi 0)) fun _ => le_rfl
  calc ∑ p ∈ P, ω p * ∑' i, ((4 : ℝ) ^ i)⁻¹ * δ (z i p)
      = ∑' i, ((4 : ℝ) ^ i)⁻¹ * ∑ p ∈ P, ω p * δ (z i p) := by
        simp_rw [← tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun p _ => (hsδ p).mul_left _]
        refine tsum_congr fun i => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ ∑' i, ((4 : ℝ) ^ i)⁻¹ * C :=
        Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hi i) (by positivity))
          (Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (hP i))
            (fun i => mul_le_mul_of_nonneg_left (hi i) (by positivity)) hsC) hsC
    _ = 4 / 3 * C := by rw [tsum_mul_right, census_tsum_inv_four_pow]

/-- One slice of the census at window ratio 5: distinct integers in `[X', 5X')`, `X' ≥ 3^k`,
weights `≤ t / X'`, and a lift `y ↦ 4^i y + (4^i - 1)/3` (a permutation of `G_k`). -/
theorem census_slice {k t : ℕ} {X' : ℝ} (hX : (3 : ℝ) ^ k ≤ X') {ι : Type*} (P : Finset ι)
    (ω : ι → ℝ) (s : ι → ℤ) (hωle : ∀ p ∈ P, ω p ≤ t / X')
    (hs : ∀ p ∈ P, X' ≤ s p ∧ (s p : ℝ) < 5 * X') (hinj : Set.InjOn s P)
    (Φ : ResidueGroup k → ℝ) (hΦ : 0 ≤ Φ) (i : ℕ) :
    ∑ p ∈ P, ω p * Φ ((4 ^ i * s p + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) ≤
      33 * t * residueAvg k Φ := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have hX0 : 0 < X' := lt_of_lt_of_le h3 hX
  set c : ℤ := (4 ^ i - 1) / 3 with hc
  set g : ResidueGroup k → ℝ := fun y => Φ ((4 : ResidueGroup k) ^ i * y + (c : ResidueGroup k))
    with hg
  have hgp : ∀ p, Φ ((4 ^ i * s p + c : ℤ) : ResidueGroup k) = g (s p : ResidueGroup k) := by
    intro p
    simp only [hg]
    push_cast
    rfl
  have hu : IsUnit ((4 : ResidueGroup k) ^ i) := by
    refine IsUnit.pow _ ?_
    rw [show (4 : ResidueGroup k) = 2 * 2 by norm_num]
    exact (isUnit_two_residueGroup k).mul (isUnit_two_residueGroup k)
  have hbij : Function.Bijective (fun y : ResidueGroup k => (4 : ResidueGroup k) ^ i * y + c) := by
    refine Finite.injective_iff_bijective.1 fun y y' h => ?_
    simp only [add_left_inj] at h
    exact hu.mul_left_cancel h
  have hsum : ∑ y, g y = ∑ y, Φ y :=
    Fintype.sum_bijective _ hbij _ _ (fun y => rfl)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hS : ∀ x ∈ P.image s, X' ≤ x ∧ (x : ℝ) ≤ X' + 4 * X' := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := hs p hp
    exact ⟨h1, by linarith⟩
  have hhist := sum_abs_le_histogram (Q := k) (P.image s) (by positivity : (0 : ℝ) ≤ 4 * X') hS g
  have hgabs : ∀ y, |g y| = g y := fun y => abs_of_nonneg (hΦ _)
  simp only [hgabs] at hhist
  have hΦs : 0 ≤ ∑ y, Φ y := sum_nonneg fun y _ => hΦ y
  calc ∑ p ∈ P, ω p * Φ ((4 ^ i * s p + c : ℤ) : ResidueGroup k)
      ≤ ∑ p ∈ P, t / X' * g (s p : ResidueGroup k) :=
        sum_le_sum fun p hp => by rw [hgp]; exact mul_le_mul_of_nonneg_right (hωle p hp) (hΦ _)
    _ = t / X' * ∑ x ∈ P.image s, g (x : ResidueGroup k) := by rw [← mul_sum, sum_image hinj]
    _ ≤ t / X' * ((4 * X' / 3 ^ k + 1) * ∑ y, Φ y) := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_left hhist (by positivity)
    _ ≤ t / X' * ((5 * X' / 3 ^ k) * ∑ y, Φ y) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hΦs) (by positivity)
        rw [show 5 * X' / 3 ^ k = 4 * X' / 3 ^ k + X' / 3 ^ k by ring]
        have : 1 ≤ X' / 3 ^ k := by rw [le_div_iff₀ h3]; linarith
        linarith
    _ = 5 * t * ((3 : ℝ) ^ k)⁻¹ * ∑ y, Φ y := by
        field_simp
    _ ≤ 33 * t * residueAvg k Φ := by
        rw [residueAvg, zpow_neg, zpow_natCast]
        have : (0 : ℝ) ≤ t * ((3 : ℝ) ^ k)⁻¹ * ∑ y, Φ y := by positivity
        nlinarith

/-- **Generic census.** -/
theorem census_generic {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) {X' : ℝ} (hX : (3 : ℝ) ^ k ≤ X')
    {ι : Type*} (P : Finset ι) (ω : ι → ℝ) (s : ι → ℤ) (hω0 : ∀ p ∈ P, 0 ≤ ω p)
    (hωle : ∀ p ∈ P, ω p ≤ t / X') (hs : ∀ p ∈ P, X' ≤ s p ∧ (s p : ℝ) < 5 * X')
    (hinj : Set.InjOn s P) :
    ∑ p ∈ P, ω p * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ *
        refDensity k ((4 ^ i * s p + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) ≤
      2 ^ 177 * (t : ℝ) ^ (14 / 11 : ℝ) * ∑ p ∈ P, ω p + 2 ^ (-32 : ℤ) := by
  set n := countLevel t with hn_def
  set B := countHeight t with hB_def
  have hn := mxGateLevel_le_countLevel ht
  have hB0 : 0 < B := by
    have hn0 : (0 : ℝ) < countLevel t := by exact_mod_cast countLevel_pos ht
    have hL0 : 0 < Real.log (countLevel t) := log_countLevel_pos ht
    have hsq0 := Real.sqrt_pos.2 (mul_pos hn0 hL0)
    rw [hB_def, countHeight_def]
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hΦavg := residueAvg_clipRemainder_le hk hn hB0
  have hall := countAllowance_lt ht
  rw [show ((countLevel t : ℝ) ^ (-8 : ℤ)) = ((countLevel t : ℝ) ^ 8)⁻¹ by
    rw [zpow_neg, zpow_ofNat]] at hall
  have hBlt := countHeight_lt ht
  generalize 2 * ((n : ℝ) ^ 8)⁻¹ + 2 ^ 13 * √(n * Real.log n) / B +
    2 ^ 365 * (n : ℝ) ^ (-(amix .o : ℝ)) * Real.log n = E at hΦavg hall
  set Φ : ResidueGroup k → ℝ := clipRemainder k n B with hΦdef
  have hΦ : 0 ≤ Φ := fun y => clipRemainder_nonneg k n B y
  have hρ : ∀ y, refDensity k y ≤ B / 2 + Φ y := fun y => by
    have h1 := refDensity_le_clipDensity_add_clipRemainder k n B y
    have h2 := clipDensity_le_half (min k n) n hB0 (residueReduction (min_le_left k n) y)
    simp only [Φ]
    linarith
  set z : ℕ → ι → ResidueGroup k := fun i p =>
    ((4 ^ i * s p + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) with hz
  have herr : ∑ p ∈ P, ω p * ∑' i, ((4 : ℝ) ^ i)⁻¹ * Φ (z i p) ≤
      4 / 3 * (33 * t * residueAvg k Φ) :=
    census_sum_mul_tsum_le hω0 hΦ fun i => census_slice hX P ω s hωle hs hinj Φ hΦ i
  have hω : 0 ≤ ∑ p ∈ P, ω p := sum_nonneg hω0
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc ∑ p ∈ P, ω p * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ * refDensity k (z i p)
      ≤ ∑ p ∈ P, ω p * (B / 2 * (4 / 3) + ∑' i, ((4 : ℝ) ^ i)⁻¹ * Φ (z i p)) :=
        Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (census_tsum_le hΦ hρ (z · p)) (hω0 p hp)
    _ = B / 2 * (4 / 3) * ∑ p ∈ P, ω p +
          ∑ p ∈ P, ω p * ∑' i, ((4 : ℝ) ^ i)⁻¹ * Φ (z i p) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ B / 2 * (4 / 3) * ∑ p ∈ P, ω p + 4 / 3 * (33 * t * E) := by
        gcongr
        exact herr.trans (by gcongr)
    _ ≤ 2 ^ 177 * (t : ℝ) ^ (14 / 11 : ℝ) * ∑ p ∈ P, ω p + 2 ^ (-32 : ℤ) := by
        have h1 : B / 2 * (4 / 3) * ∑ p ∈ P, ω p ≤
            2 ^ 177 * (t : ℝ) ^ (14 / 11 : ℝ) * ∑ p ∈ P, ω p :=
          mul_le_mul_of_nonneg_right (by rw [← hB_def] at hBlt; linarith) hω
        have h2 : 4 / 3 * (33 * t * E) = 44 * t * E := by ring
        have h3 := hall
        generalize (2 : ℝ) ^ (-32 : ℤ) = c at h3 ⊢
        linarith

/-! ## Lifts -/

/-- Insert `2i` zeros before the final letter. -/
def liftWord (v : BWord) (i : ℕ) : BWord := v.dropLast ++ List.replicate (2 * i) false ++ [true]

theorem bsrc_replicate_false (k : ℕ) (y : ℚ) : bsrc (List.replicate k false) y = 2 ^ k * y := by
  induction k generalizing y with
  | zero => simp [bsrc]
  | succ k ih =>
    rw [List.replicate_succ]
    change bsrc (List.replicate k false) (bstep false y) = _
    rw [ih]
    simp only [bstep, Bool.false_eq_true, ↓reduceIte, pow_succ]
    ring

theorem bwt_replicate_false (k : ℕ) : bwt (List.replicate k false) = 1 / 2 ^ k := by
  simp [bwt, ones, List.count_replicate]

/-- Shortening the zero run before the final `1` keeps a first passage, as long as the value
stays at least `ℓ`. -/
theorem isFP_shorten {ℓ : ℝ} {u q : BWord} {j : ℕ} (hv : IsFP ℓ (u ++ [true]))
    (hu : u = q ++ List.replicate j false) (hY : ℓ ≤ Yv (q ++ [true])) :
    IsFP ℓ (q ++ [true]) := by
  refine ⟨List.getLast?_eq_some_iff.2 ⟨q, rfl⟩, hY, fun i hi hil hb => ?_⟩
  simp only [List.length_append, List.length_singleton] at hil
  have hqu : q.length ≤ u.length := by rw [hu]; simp
  rw [getD_append_left' (by omega)] at hb
  rw [List.take_append_of_le_length (by omega)]
  have e1 : q.take i = (u ++ [true]).take i := by
    rw [List.take_append_of_le_length (by omega), hu, List.take_append_of_le_length (by omega)]
  have e2 : q.getD (i - 1) false = (u ++ [true]).getD (i - 1) false := by
    rw [getD_append_left' (by omega), hu, getD_append_left' (by omega)]
  rw [e1]
  rw [e2] at hb
  exact hv.2.2 i hi (by simp; omega) hb

/-- Every terminal word is a lift of a terminal word with overshoot `< 2` (remove
`2⌊o/2⌋` zeros before the final `1`). -/
theorem exists_reduce {ℓ : ℝ} (hℓ : 0 < ℓ) {N m : ℕ} {v : BWord} (hv : v ∈ FT ℓ N m) :
    ∃ v' ∈ FT ℓ N m, ovs v' ℓ < 2 ∧ ∃ i, v = liftWord v' i := by
  obtain ⟨hvN, hFP, hov⟩ := mem_FT.1 hv
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 hFP.1
  have H : ∀ i, 0 < i → i ≤ u.length → u.getD (i - 1) false = true → Yv (u.take i) < ℓ := by
    intro i hi hiu hb
    have := hFP.2.2 i hi (by simp; omega) (by rw [getD_append_left' (by omega)]; exact hb)
    rwa [List.take_append_of_le_length hiu] at this
  have hYu : Yv (u ++ [true]) = Yv u + (1 - L3) := by rw [Yv_append, Yv_true]
  have hL := one_lt_L3
  set o := ovs (u ++ [true]) ℓ with ho
  have ho0 : 0 ≤ o := by rw [ho, ovs]; linarith [hFP.2.1]
  set i := ⌊o / 2⌋₊ with hi
  have hi1 : (i : ℝ) ≤ o / 2 := Nat.floor_le (by positivity)
  have hi2 : o / 2 < i + 1 := Nat.lt_floor_add_one _
  -- the last `2i` bits of `u` are zero
  have hz : 2 * i ≤ u.length ∧ ∀ k, u.length - 2 * i ≤ k → k < u.length →
      u.getD k false = false := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · refine ⟨by omega, fun k hk1 hk2 => by omega⟩
    · obtain ⟨c, hc⟩ : ∃ c, 2 * i = c + 1 := ⟨2 * i - 1, by omega⟩
      have hY : ℓ + c ≤ Yv u := by
        have : (c : ℝ) + 1 = 2 * i := by exact_mod_cast hc.symm
        unfold ovs at ho
        linarith
      rw [hc]
      exact trailing_zeros (by linarith) u H c hY
  set q := u.take (u.length - 2 * i) with hq
  have hu : u = q ++ List.replicate (2 * i) false := by
    have := eq_take_append_replicate (j := u.length - 2 * i) (by omega)
      (fun k hk1 hk2 => hz.2 k hk1 hk2)
    rwa [show u.length - (u.length - 2 * i) = 2 * i by omega] at this
  have hYq : Yv (q ++ [true]) = Yv (u ++ [true]) - 2 * i := by
    have h1 : Yv u = Yv q + 2 * i := by
      conv_lhs => rw [hu]
      rw [Yv_append, Yv_replicate_false]
      push_cast
      ring
    rw [Yv_append, Yv_true, hYu, h1]
    ring
  have hov' : ovs (q ++ [true]) ℓ = o - 2 * i := by
    rw [ho, ovs, ovs, hYq]
    ring
  refine ⟨q ++ [true], mem_FT.2 ⟨?_, isFP_shorten hFP hu ?_, ?_⟩, ?_, i, ?_⟩
  · have : q.length ≤ u.length := by rw [hq, List.length_take]; omega
    simp only [List.length_append, List.length_singleton] at hvN ⊢
    omega
  · have : ℓ ≤ Yv (u ++ [true]) - 2 * i := by unfold ovs at ho; linarith
    rw [hYq]
    exact this
  · rw [hov']
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    linarith
  · rw [hov']
    linarith
  · rw [liftWord, List.dropLast_concat, ← hu]

theorem bsrc_liftWord {v : BWord} (hv : v.getLast? = some true) (i : ℕ) (n : ℚ) :
    bsrc (liftWord v i) n = 4 ^ i * bsrc v n + (4 ^ i - 1) / 3 := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.1 hv
  have h1 : ∀ z : ℚ, bsrc [true] z = (2 * z - 1) / 3 := fun z => rfl
  simp only [liftWord, List.dropLast_concat, bsrc_append, bsrc_replicate_false, h1, pow_mul]
  ring

theorem bwt_liftWord {v : BWord} (hv : v.getLast? = some true) (i : ℕ) :
    bwt (liftWord v i) = bwt v / 4 ^ i := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.1 hv
  simp only [liftWord, List.dropLast_concat, bwt_append, bwt_replicate_false, pow_mul]
  norm_num
  ring

theorem bvalid_liftWord_iff {v : BWord} (hv : v.getLast? = some true) (i : ℕ) (n : ℤ) :
    BValid (n : ℚ) (liftWord v i) ↔ BValid (n : ℚ) v := by
  obtain ⟨c, hc⟩ : (3 : ℤ) ∣ 4 ^ i - 1 := by
    have := sub_dvd_pow_sub_pow (4 : ℤ) 1 i
    simpa using this
  have hc' : ((4 : ℚ) ^ i - 1) / 3 = c := by
    have : ((4 : ℤ) ^ i - 1 : ℚ) = 3 * c := by exact_mod_cast hc
    push_cast at this
    rw [this]
    ring
  rw [bvalid_iff_exists_int, bvalid_iff_exists_int, bsrc_liftWord hv, hc']
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨m, hm⟩ := boff_mul_two_pow v
    have ha := affine_identity v n
    refine exists_int_of_mul_pow (a := ones v) (b := 2 * i)
      (p := 2 ^ v.length * n - m) (r := z - c) ?_ ?_
    · push_cast
      rw [← hm, ← bwt_mul_two_pow v]
      linear_combination (-(2 : ℚ) ^ v.length) * ha
    · push_cast
      rw [pow_mul]
      norm_num
      linear_combination hz
  · rintro ⟨y, hy⟩
    exact ⟨4 ^ i * y + c, by rw [hy]; push_cast; ring⟩

/-- `(4^i - 1)/3` is an integer. -/
theorem three_dvd_four_pow_sub_one (i : ℕ) : (3 : ℤ) ∣ 4 ^ i - 1 := by
  have := sub_dvd_pow_sub_pow (4 : ℤ) 1 i
  simpa using this

/-- **Lifted sum**: a terminal sum at an integer source is at most the sum over
the reduced words (overshoot `< 2`) of the damped lift series. -/
theorem sum_bterm_le_lifts (k : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (N m : ℕ) (s : ℤ) :
    ∑ v ∈ FT ℓ N m, Sched.bterm k (s : ℚ) v ≤
      ∑ v' ∈ (FT ℓ N m).filter (fun v' => BValid (s : ℚ) v' ∧ ovs v' ℓ < 2),
        (bwt v' : ℝ) * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ *
          refDensity k ((4 ^ i * (bsrc v' s).num + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) := by
  classical
  set F := FT ℓ N m with hF
  set G := F.filter (fun v' => BValid (s : ℚ) v' ∧ ovs v' ℓ < 2) with hG
  have hex : ∀ v ∈ F, ∃ q : BWord × ℕ, q.1 ∈ F ∧ ovs q.1 ℓ < 2 ∧ v = liftWord q.1 q.2 :=
    fun v hv => by
      obtain ⟨v', hv', ho, i, rfl⟩ := exists_reduce hℓ hv
      exact ⟨(v', i), hv', ho, rfl⟩
  choose! r hr using hex
  set g : BWord × ℕ → ℝ := fun q => if BValid (s : ℚ) q.1 then (bwt q.1 : ℝ) *
      (((4 : ℝ) ^ q.2)⁻¹ * refDensity k ((4 ^ q.2 * (bsrc q.1 s).num + (4 ^ q.2 - 1) / 3 : ℤ) :
        ResidueGroup k)) else 0 with hg
  have hterm : ∀ v ∈ F, Sched.bterm k (s : ℚ) v = g (r v) := by
    intro v hv
    obtain ⟨h1, -, h3⟩ := hr v hv
    have hlast : (r v).1.getLast? = some true := (mem_FT.1 h1).2.1.1
    conv_lhs => rw [h3]
    unfold Sched.bterm
    simp only [hg]
    by_cases hval : BValid (s : ℚ) (r v).1
    · rw [if_pos ((bvalid_liftWord_iff hlast (r v).2 s).2 hval), if_pos hval]
      obtain ⟨z, hz⟩ := bvalid_iff_exists_int.1 hval
      rw [bsrc_liftWord hlast, bwt_liftWord hlast, hz, Rat.num_intCast]
      have hc : ((4 : ℚ) ^ (r v).2 - 1) / 3 = ((((4 : ℤ) ^ (r v).2 - 1) / 3 : ℤ) : ℚ) := by
        rw [Int.cast_div (three_dvd_four_pow_sub_one _) (by norm_num)]
        push_cast
        ring
      have e : (4 : ℚ) ^ (r v).2 * z + ((4 : ℚ) ^ (r v).2 - 1) / 3 =
          (((4 ^ (r v).2 * z + (4 ^ (r v).2 - 1) / 3 : ℤ)) : ℚ) := by
        rw [hc]
        push_cast
        ring
      rw [e, Rat.num_intCast]
      push_cast
      ring
    · rw [if_neg (fun h => hval ((bvalid_liftWord_iff hlast (r v).2 s).1 h)), if_neg hval]
  have hinj : Set.InjOn r F := fun v hv v' hv' h => by
    rw [(hr v hv).2.2, (hr v' hv').2.2, h]
  have hg0 : ∀ q, 0 ≤ g q := by
    intro q
    simp only [hg]
    split_ifs
    · have := bwt_pos q.1
      have h1 : (0 : ℝ) ≤ bwt q.1 := by exact_mod_cast this.le
      exact mul_nonneg h1 (mul_nonneg (by positivity) (refDensity_nonneg _ _))
    · exact le_rfl
  rw [sum_congr rfl hterm, ← sum_image hinj]
  set T := F.image r with hT
  have hsub : T.filter (fun q => g q ≠ 0) ⊆ G ×ˢ (T.image Prod.snd) := by
    intro q hq
    obtain ⟨hqT, hq0⟩ := mem_filter.1 hq
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hqT
    have hval : BValid (s : ℚ) (r v).1 := by
      by_contra h
      apply hq0
      simp only [hg, if_neg h]
    exact mem_product.2 ⟨mem_filter.2 ⟨(hr v hv).1, hval, (hr v hv).2.1⟩,
      mem_image_of_mem _ hqT⟩
  calc ∑ q ∈ T, g q = ∑ q ∈ T.filter (fun q => g q ≠ 0), g q := (sum_filter_ne_zero _).symm
    _ ≤ ∑ q ∈ G ×ˢ (T.image Prod.snd), g q :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg0 _
    _ = ∑ v' ∈ G, ∑ i ∈ T.image Prod.snd, g (v', i) := sum_product _ _ _
    _ ≤ _ := by
        refine sum_le_sum fun v' hv' => ?_
        have hval := (mem_filter.1 hv').2.1
        simp only [hg, if_pos hval]
        rw [← mul_sum]
        have hb : (0 : ℝ) ≤ bwt v' := by exact_mod_cast (bwt_pos v').le
        refine mul_le_mul_of_nonneg_left ?_ hb
        refine Summable.sum_le_tsum _ (fun i _ => mul_nonneg (by positivity)
          (refDensity_nonneg _ _)) ?_
        exact summable_inv_four_pow_mul_of_le (fun _ => refDensity_nonneg _ _)
          fun i => Finset.single_le_sum (fun y _ => refDensity_nonneg k y) (Finset.mem_univ _)

/-! ## Terminal pairs -/

namespace Sched

variable {σ : Sched}

/-- The terminal pairs `(w, v')`: `w ∈ L_J(t)`, `v' ∈ FT_J(ℓ_{d(w)})` valid at `s_w`, with
overshoot `< 2`. -/
noncomputable def termPairs (σ : Sched) (J : ℕ) (X : ℝ) (t : ℕ) : Finset (BWord × BWord) :=
  (σ.fam J).biUnion fun w => ((σ.FTJ J X t (ones w)).filter fun v =>
    BValid (t : ℚ) w ∧ BValid (bsrc w t) v ∧ ovs v (σ.ell J X t (ones w)) < 2).image
      fun v => (w, v)

/-- `β^term = ∑_{(w, v')} wt(w v')`. -/
noncomputable def betaTerm (σ : Sched) (J : ℕ) (X : ℝ) (t : ℕ) : ℝ :=
  ∑ p ∈ σ.termPairs J X t, (bwt p.1 : ℝ) * bwt p.2

/-- The source `src(w v', t)`. -/
def pairSrc (p : BWord × BWord) (t : ℕ) : ℚ := bsrc (p.1 ++ p.2) t

theorem mem_termPairs {J : ℕ} {X : ℝ} {t : ℕ} {p : BWord × BWord} :
    p ∈ σ.termPairs J X t ↔ p.1 ∈ σ.fam J ∧ p.2 ∈ σ.FTJ J X t (ones p.1) ∧
      BValid (t : ℚ) p.1 ∧ BValid (bsrc p.1 t) p.2 ∧ ovs p.2 (σ.ell J X t (ones p.1)) < 2 := by
  simp only [termPairs, mem_biUnion, mem_image, mem_filter]
  constructor
  · rintro ⟨w, hw, v, ⟨hv, h1, h2, h3⟩, rfl⟩
    exact ⟨hw, hv, h1, h2, h3⟩
  · rintro ⟨hw, hv, h1, h2, h3⟩
    exact ⟨p.1, hw, p.2, ⟨hv, h1, h2, h3⟩, rfl⟩

/-- The source of a terminal pair is a positive integer. -/
theorem exists_pairSrc_eq {J : ℕ} {X : ℝ} {t : ℕ} (ht : 1 ≤ t) {p : BWord × BWord}
    (hp : p ∈ σ.termPairs J X t) : ∃ s : ℕ, 1 ≤ s ∧ pairSrc p t = s := by
  obtain ⟨-, -, h1, h2, -⟩ := mem_termPairs.1 hp
  obtain ⟨z, hz⟩ := bvalid_iff_exists_int.1 h2
  have hval : BValid (((t : ℤ)) : ℚ) (p.1 ++ p.2) := by
    rw [bvalid_append_iff]
    push_cast
    exact ⟨h1, h2⟩
  have hpos := bsrc_pos_of_valid (by exact_mod_cast ht) hval
  have hps : pairSrc p t = z := by rw [pairSrc, bsrc_append, hz]
  push_cast at hpos
  rw [← pairSrc, hps] at hpos
  have hz1 : 1 ≤ z := by exact_mod_cast hpos
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hps]
  have : ((z.toNat : ℤ) : ℚ) = (z : ℚ) := by rw [Int.toNat_of_nonneg (by omega)]
  exact_mod_cast this.symm

/-- Sources of terminal pairs are integers. -/
theorem pairSrc_eq_num {J : ℕ} {X : ℝ} {t : ℕ} {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    pairSrc p t = (pairSrc p t).num := by
  obtain ⟨-, -, -, h2, -⟩ := mem_termPairs.1 hp
  obtain ⟨z, hz⟩ := bvalid_iff_exists_int.1 h2
  have hps : pairSrc p t = z := by rw [pairSrc, bsrc_append, hz]
  rw [hps, Rat.num_intCast]

/-- Terminal words of a reachable class have length at most `ℓmax_J/μ + ζ_J`. -/
theorem length_le_of_mem_FTJ (hσ : σ.Good) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) {v : BWord}
    (hv : v ∈ σ.FTJ J X t d) : (v.length : ℝ) ≤ σ.lmax J / mu + σ.zeta J := by
  have hmu := mu_pos
  have hz1 := zeta_ge_one hσ hJ
  have hvN : v.length ≤ σ.Ncap J (σ.ell J X t d) := (mem_FT.1 hv).1
  have hx0 : 0 ≤ σ.ell J X t d / mu + σ.zeta J := by
    have : 0 ≤ σ.ell J X t d := by linarith
    positivity
  have hN : (σ.Ncap J (σ.ell J X t d) : ℝ) ≤ σ.ell J X t d / mu + σ.zeta J := Nat.floor_le hx0
  have h1 : (v.length : ℝ) ≤ σ.Ncap J (σ.ell J X t d) := by exact_mod_cast hvN
  have h2 : σ.ell J X t d / mu ≤ σ.lmax J / mu := div_le_div_of_nonneg_right hℓ2 hmu.le
  linarith

/-- **The exact source identity** of a terminal pair `u = w v'`:
`src · t = X 2^{o(v')} (t - off(u))`, with `o(v') ∈ [0, 2)` and
`0 ≤ off(u) ≤ 3/4 + 2^{-100} + 2^{-10}` (the terminal offset is negligible by `toff`). -/
theorem pairSrc_mul_t (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    ∃ A : ℝ, 1 ≤ A ∧ A < 4 ∧ (pairSrc p t : ℝ) * t = X * A * (t - boff (p.1 ++ p.2)) ∧
      0 ≤ (boff (p.1 ++ p.2) : ℝ) ∧
      (boff (p.1 ++ p.2) : ℝ) ≤ 3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-10 : ℤ) := by
  obtain ⟨hw, hv, -, -, hov⟩ := mem_termPairs.1 hp
  obtain ⟨hwl, hd1, hd2, hwoff⟩ := mem_fam hσ hw
  obtain ⟨hX0, hXr⟩ := hX
  obtain ⟨hl1, hl2⟩ := hXr (ones p.1) hd1 hd2
  obtain ⟨-, hFP, -⟩ := mem_FT.1 hv
  have hvlen := length_le_of_mem_FTJ hσ hJ hl1 hl2 hv
  set d := ones p.1 with hd
  set ℓ := σ.ell J X t d with hℓ
  set o := ovs p.2 ℓ with ho
  have ho0 : 0 ≤ o := by rw [ho, ovs]; linarith [hFP.2.1]
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have harg : 0 < X * 3 ^ d / (t * 2 ^ σ.S J) := by positivity
  have h2l : (2 : ℝ) ^ ℓ = X * 3 ^ d / (t * 2 ^ σ.S J) :=
    Real.rpow_logb (by norm_num) (by norm_num) harg
  have hY : Yv p.2 = ℓ + o := by rw [ho, ovs]; ring
  have h2o : (2 : ℝ) ^ Yv p.2 = 2 ^ ℓ * 2 ^ o := by rw [hY, Real.rpow_add (by norm_num)]
  have hA1 : (1 : ℝ) ≤ 2 ^ o := Real.one_le_rpow (by norm_num) ho0
  have hA4 : (2 : ℝ) ^ o < 4 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hov
    rwa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
  have hA0 : (0 : ℝ) < 2 ^ o := by positivity
  have haff := affine_identity (p.1 ++ p.2) (t : ℚ)
  have haffR : (t : ℝ) = (bwt (p.1 ++ p.2) : ℝ) * (pairSrc p t : ℝ) +
      (boff (p.1 ++ p.2) : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) haff
    push_cast at this
    exact this
  have key : (3 : ℝ) ^ ones p.2 / 2 ^ p.2.length = 1 / (2 ^ ℓ * 2 ^ o) := by
    rw [← h2o, two_rpow_Yv]
    field_simp
  have hbwt : (bwt (p.1 ++ p.2) : ℝ) = t / (X * 2 ^ o) := by
    rw [bwt_append]
    push_cast
    simp only [bwt]
    push_cast
    rw [hwl, key, h2l]
    field_simp
    try rfl
  have hmain : (t / (X * 2 ^ o)) * (pairSrc p t : ℝ) = t - boff (p.1 ++ p.2) := by
    rw [← hbwt]
    linarith
  refine ⟨2 ^ o, hA1, hA4, ?_, ?_, ?_⟩
  · calc (pairSrc p t : ℝ) * t = X * 2 ^ o * ((t / (X * 2 ^ o)) * (pairSrc p t : ℝ)) := by
          field_simp
      _ = _ := by rw [hmain]
  · exact_mod_cast boff_nonneg _
  · rw [boff_append]
    push_cast
    have hb2 : (boff p.2 : ℝ) ≤ 3 ^ p.2.length / 2 ^ p.2.length := by
      have h := boff_le p.2
      have h' : (boff p.2 : ℝ) ≤ (3 / 2) ^ p.2.length - 1 := by
        have h'' := (Rat.cast_le (K := ℝ)).2 h
        push_cast at h''
        exact h''
      rw [← div_pow]
      linarith
    have hb0 : (0 : ℝ) ≤ boff p.2 := by exact_mod_cast boff_nonneg _
    have hw1 : (bwt p.1 : ℝ) ≤ 3 ^ σ.dmaxF J / 2 ^ σ.S J := by
      simp only [bwt]
      push_cast
      rw [hwl]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd2) (by positivity)
    have htoff := hσ.toff J hJ p.2.length hvlen
    have htoffR : (3 : ℝ) ^ p.2.length * 3 ^ σ.dmaxF J * 2 ^ 10 ≤
        2 ^ p.2.length * 2 ^ σ.S J := by exact_mod_cast htoff
    have hprod : (bwt p.1 : ℝ) * boff p.2 ≤ 2 ^ (-10 : ℤ) := by
      calc (bwt p.1 : ℝ) * boff p.2 ≤ 3 ^ σ.dmaxF J / 2 ^ σ.S J *
            (3 ^ p.2.length / 2 ^ p.2.length) :=
            mul_le_mul hw1 hb2 hb0 (by positivity)
        _ ≤ 2 ^ (-10 : ℤ) := by
            rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 2 ^ 10 by norm_num, div_mul_div_comm,
              div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h1 := hwoff
    generalize (2 : ℝ) ^ (-100 : ℤ) = a at h1 ⊢
    generalize (2 : ℝ) ^ (-10 : ℤ) = c at hprod ⊢
    linarith

/-- **Distinct sources** (same length: `eq_of_bsrc_eq`; different lengths: `t` periodic). -/
theorem injOn_pairSrc {t : ℕ} (ht : 1 ≤ t) (hper : ¬ TPeriodic t) {J : ℕ} {X : ℝ} :
    Set.InjOn (fun p => (pairSrc p t).num) (σ.termPairs J X t : Set (BWord × BWord)) := by
  intro p hp p' hp' h
  simp only [Finset.mem_coe] at hp hp'
  simp only at h
  obtain ⟨s, -, hs⟩ := exists_pairSrc_eq ht hp
  obtain ⟨s', -, hs'⟩ := exists_pairSrc_eq ht hp'
  rw [hs, hs'] at h
  have hss : s = s' := by
    have : ((s : ℚ)).num = ((s' : ℚ)).num := h
    have e1 : ((s : ℚ)).num = s := by exact_mod_cast Rat.num_natCast s
    have e2 : ((s' : ℚ)).num = s' := by exact_mod_cast Rat.num_natCast s'
    rw [e1, e2] at this
    exact_mod_cast this
  subst hss
  have hl1 : p.1.length = p'.1.length := by
    rw [fam_length (mem_termPairs.1 hp).1, fam_length (mem_termPairs.1 hp').1]
  have hu : bsrc (p.1 ++ p.2) t = s := hs
  have hu' : bsrc (p'.1 ++ p'.2) t = s := hs'
  rcases lt_trichotomy p.2.length p'.2.length with hlt | heq | hgt
  · exfalso
    exact hper (tPeriodic_of_bsrc_eq ht (by simp only [List.length_append]; omega) hu hu')
  · have e := eq_of_bsrc_eq ht (by simp only [List.length_append]; omega) hu hu'
    obtain ⟨e1, e2⟩ := List.append_inj e hl1
    exact Prod.ext e1 e2
  · exfalso
    exact hper (tPeriodic_of_bsrc_eq ht (by simp only [List.length_append]; omega) hu' hu)

/-- **Window**: sources lie in `[X(1 - 2/t), 4X)`, and `X(1 - 2/t) ≥ 3^{k_J}`. -/
theorem pair_window (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    X * (1 - 2 / t) ≤ ((pairSrc p t).num : ℝ) ∧ ((pairSrc p t).num : ℝ) < 4 * X := by
  obtain ⟨A, hA1, hA4, hid, hb0, hb1⟩ := pairSrc_mul_t hσ ht hJ hX hp
  have hX0 := hX.1
  have hnum : ((pairSrc p t).num : ℝ) = (pairSrc p t : ℝ) := by
    have h := pairSrc_eq_num hp
    exact_mod_cast h.symm
  rw [hnum]
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have hb1' : (boff (p.1 ++ p.2) : ℝ) ≤ 1 := by
    have : (3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-10 : ℤ) : ℝ) ≤ 1 := by norm_num
    linarith
  set b := (boff (p.1 ++ p.2) : ℝ)
  set z := (pairSrc p t : ℝ)
  constructor
  · have h1 : X * (t - 2) ≤ X * A * (t - b) := by
      have : t - 2 ≤ A * (t - b) := by nlinarith
      nlinarith
    have e : X * (1 - 2 / t) = X * (t - 2) / t := by field_simp
    rw [e, div_le_iff₀ ht0]
    linarith
  · have h1 : X * A * (t - b) < 4 * X * t := by
      have : A * (t - b) < 4 * t := by nlinarith
      nlinarith
    have : z * t < 4 * X * t := by linarith
    nlinarith

theorem three_pow_le_window (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J)
    {X : ℝ} (hX : σ.Reachable J X t) (hd : σ.dminF J ≤ σ.dmaxF J) :
    (3 : ℝ) ^ σ.k J ≤ X * (1 - 2 / t) := by
  obtain ⟨hX0, hXr⟩ := hX
  obtain ⟨hl1, -⟩ := hXr (σ.dmaxF J) hd le_rfl
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have harg : 0 < X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by positivity
  have h2 : (2 : ℝ) ≤ X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by
    have := (Real.le_logb_iff_rpow_le (by norm_num) harg).1 hl1
    simpa using this
  have hX2 : 2 * t * 2 ^ σ.S J ≤ X * 3 ^ σ.dmaxF J := by
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hpack : (3 : ℝ) ^ (σ.k J + σ.dT J + σ.dmaxF J) * 2 ^ 40 ≤ 2 ^ σ.S J := by
    exact_mod_cast hσ.tpack J hJ
  have hk3 : (3 : ℝ) ^ σ.k J * 3 ^ σ.dmaxF J ≤ 2 ^ σ.S J := by
    have h1 : (3 : ℝ) ^ σ.k J * 3 ^ σ.dmaxF J ≤ 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℝ) ≤ 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) := by positivity
    nlinarith
  have e : X * (1 - 2 / t) = X * (t - 2) / t := by field_simp
  rw [e, le_div_iff₀ ht0]
  have h3 : (0 : ℝ) < 3 ^ σ.dmaxF J := by positivity
  have s1 : 2 * t * 2 ^ σ.S J * (t - 2) ≤ X * 3 ^ σ.dmaxF J * (t - 2) :=
    mul_le_mul_of_nonneg_right hX2 (by linarith)
  have s2 : (t : ℝ) * 2 ^ σ.S J ≤ 2 * t * 2 ^ σ.S J * (t - 2) := by
    have h2S : (0 : ℝ) ≤ t * 2 ^ σ.S J := by positivity
    have : (1 : ℝ) ≤ 2 * (t - 2) := by linarith
    nlinarith
  have s3 : (t : ℝ) * (3 ^ σ.k J * 3 ^ σ.dmaxF J) ≤ t * 2 ^ σ.S J :=
    mul_le_mul_of_nonneg_left hk3 ht0.le
  have h5 : (3 : ℝ) ^ σ.k J * t * 3 ^ σ.dmaxF J ≤ X * (t - 2) * 3 ^ σ.dmaxF J := by
    linarith
  exact le_of_mul_le_mul_right h5 h3

/-- **Clock data** of a terminal pair `u = w v'`: `u` is valid at `t` and ends in
`1`; the exact identity `s 3^D = (t - off(u)) 2^L` with `0 ≤ off(u) ≤ 1`; the odd-count excess
`2D ≤ L + 2Δ` with `Δ ≤ 2^{-52} log₂(s/t)`. -/
theorem pair_clockData (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    BValid (t : ℚ) (p.1 ++ p.2) ∧ (p.1 ++ p.2).getLast? = some true ∧
      0 ≤ (boff (p.1 ++ p.2) : ℝ) ∧ (boff (p.1 ++ p.2) : ℝ) ≤ 1 ∧
      ∃ Δ : ℝ, (2 * ones (p.1 ++ p.2) : ℝ) ≤ (p.1 ++ p.2).length + 2 * Δ ∧
        Δ ≤ 2 ^ (-52 : ℤ) * Real.logb 2 (((pairSrc p t).num : ℝ) / t) := by
  obtain ⟨hw, hv, hvw, hvv, -⟩ := mem_termPairs.1 hp
  obtain ⟨hwl, hd1, hd2, -⟩ := mem_fam hσ hw
  obtain ⟨A, -, -, -, hb0, hb1⟩ := pairSrc_mul_t hσ ht hJ hX hp
  have hwin := (pair_window hσ ht hJ hX hp).1
  have hX0 := hX.1
  obtain ⟨hl1, hl2⟩ := hX.2 (ones p.1) hd1 hd2
  obtain ⟨-, hFP, -⟩ := mem_FT.1 hv
  have hmu := mu_pos
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hz1 := zeta_ge_one hσ hJ
  set ℓ := σ.ell J X t (ones p.1) with hℓ
  have hvlen : (p.2.length : ℝ) ≤ ℓ / mu + σ.zeta J := by
    have hvN : p.2.length ≤ σ.Ncap J ℓ := (mem_FT.1 hv).1
    have hx0 : 0 ≤ ℓ / mu + σ.zeta J := by
      have : 0 ≤ ℓ := by linarith
      positivity
    have hN : (σ.Ncap J ℓ : ℝ) ≤ ℓ / mu + σ.zeta J := Nat.floor_le hx0
    have : (p.2.length : ℝ) ≤ σ.Ncap J ℓ := by exact_mod_cast hvN
    linarith
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
  refine ⟨?_, ?_, hb0, le_trans hb1 (by norm_num),
    (σ.dmaxF J : ℝ) - σ.S J / 2 + mu * σ.zeta J / L3, ?_, ?_⟩
  · have hval : BValid (((t : ℤ)) : ℚ) (p.1 ++ p.2) := by
      rw [bvalid_append_iff]
      push_cast
      exact ⟨hvw, hvv⟩
    simpa using hval
  · obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 hFP.1
    rw [hq, ← List.append_assoc]
    exact List.getLast?_eq_some_iff.2 ⟨_, rfl⟩
  · have hY := hFP.2.1
    unfold Yv at hY
    have hv2 : (ones p.2 : ℝ) - p.2.length / 2 ≤ mu * σ.zeta J / L3 := by
      rw [le_div_iff₀ hL3]
      have hmv : mu * p.2.length ≤ mu * (ℓ / mu + σ.zeta J) :=
        mul_le_mul_of_nonneg_left hvlen hmu.le
      have hmuℓ : mu * (ℓ / mu + σ.zeta J) = ℓ + mu * σ.zeta J := by field_simp
      have hm2 : mu * p.2.length = p.2.length - p.2.length * L3 / 2 := by
        simp only [mu]
        ring
      nlinarith
    have hd : (ones p.1 : ℝ) ≤ σ.dmaxF J := by exact_mod_cast hd2
    have hS : (p.1.length : ℝ) = σ.S J := by exact_mod_cast hwl
    simp only [ones_append, List.length_append]
    push_cast
    linarith
  · have hclock := hσ.clock J hJ
    have hnum : ((pairSrc p t).num : ℝ) = (pairSrc p t : ℝ) := by
      have h := pairSrc_eq_num hp
      exact_mod_cast h.symm
    -- `X ≥ 2 t 2^S / 3^dmax` from the top class
    have hdm : σ.dminF J ≤ σ.dmaxF J := hd1.trans hd2
    obtain ⟨hl1', -⟩ := hX.2 (σ.dmaxF J) hdm le_rfl
    have harg : 0 < X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by positivity
    have h2 : (2 : ℝ) ≤ X * 3 ^ σ.dmaxF J / (t * 2 ^ σ.S J) := by
      have := (Real.le_logb_iff_rpow_le (by norm_num) harg).1 hl1'
      simpa using this
    have hX2 : 2 * t * 2 ^ σ.S J ≤ X * 3 ^ σ.dmaxF J := by
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have h3 : (0 : ℝ) < 3 ^ σ.dmaxF J := by positivity
    have hsrc : (2 : ℝ) ^ σ.S J / 3 ^ σ.dmaxF J ≤ ((pairSrc p t).num : ℝ) / t := by
      rw [div_le_div_iff₀ h3 ht0]
      have e : X * (1 - 2 / t) = X * (t - 2) / t := by field_simp
      rw [e] at hwin
      have hw' : X * (t - 2) ≤ ((pairSrc p t).num : ℝ) * t := by
        rw [div_le_iff₀ ht0] at hwin
        exact hwin
      have s1 : 2 * t * 2 ^ σ.S J * (t - 2) ≤ X * 3 ^ σ.dmaxF J * (t - 2) :=
        mul_le_mul_of_nonneg_right hX2 (by linarith)
      have s2 : X * (t - 2) * 3 ^ σ.dmaxF J ≤ ((pairSrc p t).num : ℝ) * t * 3 ^ σ.dmaxF J :=
        mul_le_mul_of_nonneg_right hw' h3.le
      have s3 : (2 : ℝ) ^ σ.S J * t * t ≤ 2 * t * 2 ^ σ.S J * (t - 2) := by
        have h2S : (0 : ℝ) ≤ 2 ^ σ.S J * t := by positivity
        have : (t : ℝ) ≤ 2 * (t - 2) := by linarith
        nlinarith
      have s4 : (2 : ℝ) ^ σ.S J * t * t ≤ ((pairSrc p t).num : ℝ) * 3 ^ σ.dmaxF J * t := by
        nlinarith
      exact le_of_mul_le_mul_right s4 ht0
    have hlogS : Real.logb 2 ((2 : ℝ) ^ σ.S J / 3 ^ σ.dmaxF J) = σ.S J - σ.dmaxF J * L3 := by
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      simp [L3]
    have hlog : (σ.S J : ℝ) - σ.dmaxF J * L3 ≤ Real.logb 2 (((pairSrc p t).num : ℝ) / t) := by
      rw [← hlogS]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hsrc
    have h52 : (0 : ℝ) ≤ 2 ^ (-52 : ℤ) := by positivity
    exact hclock.trans (mul_le_mul_of_nonneg_left hlog h52)

/-- `X(1 - 2/t) > 0`. -/
theorem window_pos {t : ℕ} (ht : 2 ^ 10 ≤ t) {X : ℝ} (hX0 : 0 < X) : 0 < X * (1 - 2 / t) := by
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
  have : 2 / (t : ℝ) < 1 := by rw [div_lt_one ht0]; linarith
  have : 0 < 1 - 2 / (t : ℝ) := by linarith
  positivity

/-- **Weights**: `wt(w v') ≤ t / src ≤ t / X(1 - 2/t)` (from `t = wt · src + off`, `off ≥ 0`). -/
theorem pair_weight_le (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ}
    (hX : σ.Reachable J X t) {p : BWord × BWord} (hp : p ∈ σ.termPairs J X t) :
    (bwt p.1 : ℝ) * bwt p.2 ≤ t / (X * (1 - 2 / t)) := by
  have hX' := window_pos ht hX.1
  have hwin := (pair_window hσ ht hJ hX hp).1
  have hnum : ((pairSrc p t).num : ℝ) = (pairSrc p t : ℝ) := by
    have h := pairSrc_eq_num hp
    exact_mod_cast h.symm
  rw [hnum] at hwin
  have haff := affine_identity (p.1 ++ p.2) (t : ℚ)
  have haffR : (t : ℝ) = (bwt (p.1 ++ p.2) : ℝ) * (pairSrc p t : ℝ) +
      (boff (p.1 ++ p.2) : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) haff
    push_cast at this
    exact this
  have hb0 : (0 : ℝ) ≤ boff (p.1 ++ p.2) := by exact_mod_cast boff_nonneg _
  have hw0 : (0 : ℝ) ≤ bwt (p.1 ++ p.2) := by exact_mod_cast (bwt_pos _).le
  have he : (bwt (p.1 ++ p.2) : ℝ) = bwt p.1 * bwt p.2 := by rw [bwt_append]; push_cast; ring
  rw [← he, le_div_iff₀ hX']
  have : (bwt (p.1 ++ p.2) : ℝ) * (X * (1 - 2 / t)) ≤ bwt (p.1 ++ p.2) * (pairSrc p t : ℝ) :=
    mul_le_mul_of_nonneg_left hwin hw0
  linarith

/-- **(T2) census form**: `Z^term ≤ 2^{177} t^{14/11} β^term + 2^{-32}` (lifts, then
`census_generic` with `X' = X(1 - 2/t)`, `k = k_J`). -/
theorem Zterm_le_census (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) (hper : ¬ TPeriodic t) {J : ℕ}
    (hJ : 1 ≤ J) {X : ℝ} (hX : σ.Reachable J X t) :
    σ.Zterm J X t ≤ 2 ^ 177 * (t : ℝ) ^ (14 / 11 : ℝ) * σ.betaTerm J X t + 2 ^ (-32 : ℤ) := by
  classical
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  set k := σ.k J with hk
  set filt : BWord → Finset BWord := fun w => (σ.FTJ J X t (ones w)).filter fun v =>
    BValid (t : ℚ) w ∧ BValid (bsrc w t) v ∧ ovs v (σ.ell J X t (ones w)) < 2 with hfilt
  set f : BWord × BWord → ℝ := fun p => (bwt p.1 : ℝ) * bwt p.2 * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ *
    refDensity k ((4 ^ i * (pairSrc p t).num + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) with hf
  -- step 1: lifts, per word
  have hstep : σ.Zterm J X t ≤ ∑ w ∈ σ.fam J, ∑ v ∈ filt w, f (w, v) := by
    unfold Zterm
    refine sum_le_sum fun w hw => ?_
    by_cases hv : BValid (t : ℚ) w
    · rw [if_pos hv]
      obtain ⟨-, h1, h2, -⟩ := mem_fam hσ hw
      obtain ⟨hl1, -⟩ := hX.2 (ones w) h1 h2
      obtain ⟨sw, hsw⟩ := bvalid_iff_exists_int.1 hv
      have hL := sum_bterm_le_lifts k (by linarith : (0 : ℝ) < σ.ell J X t (ones w))
        (σ.Ncap J (σ.ell J X t (ones w))) (σ.mT J) sw
      have hfeq : filt w = (FT (σ.ell J X t (ones w)) (σ.Ncap J (σ.ell J X t (ones w)))
          (σ.mT J)).filter (fun v' => BValid (sw : ℚ) v' ∧ ovs v' (σ.ell J X t (ones w)) < 2) := by
        simp only [hfilt, FTJ, hsw]
        refine filter_congr fun v _ => ?_
        simp [hv]
      have hb : (0 : ℝ) ≤ bwt w := by exact_mod_cast (bwt_pos w).le
      rw [hfeq, hsw]
      calc (bwt w : ℝ) * ∑ v ∈ σ.FTJ J X t (ones w), bterm k (sw : ℚ) v
          ≤ (bwt w : ℝ) * ∑ v' ∈ (FT (σ.ell J X t (ones w)) (σ.Ncap J (σ.ell J X t (ones w)))
              (σ.mT J)).filter (fun v' => BValid (sw : ℚ) v' ∧
                ovs v' (σ.ell J X t (ones w)) < 2),
              (bwt v' : ℝ) * ∑' i : ℕ, ((4 : ℝ) ^ i)⁻¹ * refDensity k
                ((4 ^ i * (bsrc v' sw).num + (4 ^ i - 1) / 3 : ℤ) : ResidueGroup k) :=
            mul_le_mul_of_nonneg_left hL hb
        _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun v' _ => ?_
            simp only [hf, pairSrc, bsrc_append, hsw]
            ring
    · rw [if_neg hv]
      refine sum_nonneg fun v hv' => ?_
      exact absurd (mem_filter.1 hv').2.1 hv
  -- step 2: the double sum is the sum over terminal pairs
  have hpairs : ∑ w ∈ σ.fam J, ∑ v ∈ filt w, f (w, v) = ∑ p ∈ σ.termPairs J X t, f p := by
    unfold termPairs
    rw [sum_biUnion]
    · refine sum_congr rfl fun w _ => ?_
      rw [sum_image]
      intro a _ b _ h
      exact (Prod.ext_iff.1 h).2
    · intro w _ w' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro q hq hq'
      obtain ⟨v, -, rfl⟩ := mem_image.1 hq
      obtain ⟨v', -, h⟩ := mem_image.1 hq'
      exact hne (Prod.ext_iff.1 h).1.symm
  rw [hpairs] at hstep
  refine hstep.trans ?_
  rcases (σ.termPairs J X t).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · have hb : σ.betaTerm J X t = 0 := by simp [betaTerm, h]
    rw [h, sum_empty, hb, mul_zero, zero_add]
    positivity
  have hd : σ.dminF J ≤ σ.dmaxF J := by
    obtain ⟨-, h1, h2, -⟩ := mem_fam hσ (mem_termPairs.1 hp0).1
    omega
  have h3k := three_pow_le_window hσ ht hJ hX hd
  have hX' := window_pos ht hX.1
  have ht2 : (2 : ℝ) ^ 10 ≤ t := by exact_mod_cast ht
  have h45 : 4 * X ≤ 5 * (X * (1 - 2 / t)) := by
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht2
    have : 10 / (t : ℝ) ≤ 1 := by rw [div_le_one ht0]; linarith
    have hX0 := hX.1
    have e : 5 * (X * (1 - 2 / t)) = 5 * X - X * (10 / t) := by ring
    rw [e]
    nlinarith
  have hk1 : 1 ≤ k := le_trans (by rw [mxGateLevel_def]; exact Nat.one_le_two_pow) (hσ.gate J)
  have hcen := census_generic (k := k) (t := t) hk1 ht1 h3k (σ.termPairs J X t)
    (fun p => (bwt p.1 : ℝ) * bwt p.2) (fun p => (pairSrc p t).num)
    (fun p _ => mul_nonneg (by exact_mod_cast (bwt_pos _).le) (by exact_mod_cast (bwt_pos _).le))
    (fun p hp => pair_weight_le hσ ht hJ hX hp)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := pair_window hσ ht hJ hX hp
      exact ⟨h1, by linarith⟩)
    (injOn_pairSrc ht1 hper)
  simpa only [hf, betaTerm, mul_assoc] using hcen

/-- **Count**: `#Src ≥ X(1 - 2/t) β^term / t` (weights `≤ t / s ≤ t / X(1 - 2/t)`). -/
theorem card_src_ge (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) (hper : ¬ TPeriodic t) {J : ℕ}
    (hJ : 1 ≤ J) {X : ℝ} (hX : σ.Reachable J X t) :
    X * (1 - 2 / t) * σ.betaTerm J X t / t ≤
      (((σ.termPairs J X t).image fun p => (pairSrc p t).num).card : ℝ) := by
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  rw [card_image_of_injOn (injOn_pairSrc ht1 hper)]
  have hX' := window_pos ht hX.1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hsum : σ.betaTerm J X t ≤ (σ.termPairs J X t).card * (t / (X * (1 - 2 / t))) := by
    have := sum_le_card_nsmul (σ.termPairs J X t) (fun p => (bwt p.1 : ℝ) * bwt p.2)
      (t / (X * (1 - 2 / t))) (fun p hp => pair_weight_le hσ ht hJ hX hp)
    rw [nsmul_eq_mul] at this
    exact this
  rw [div_le_iff₀ ht0]
  calc X * (1 - 2 / t) * σ.betaTerm J X t
      ≤ X * (1 - 2 / t) * ((σ.termPairs J X t).card * (t / (X * (1 - 2 / t)))) :=
        mul_le_mul_of_nonneg_left hsum hX'.le
    _ = (σ.termPairs J X t).card * (t / (X * (1 - 2 / t)) * (X * (1 - 2 / t))) := by ring
    _ = (σ.termPairs J X t).card * t := by rw [div_mul_cancel₀ _ hX'.ne']

end Sched

end CollatzPosDens.Level.FixedTime
