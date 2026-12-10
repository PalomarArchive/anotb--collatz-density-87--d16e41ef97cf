module

public import Level.FixedTime.Word
public import CollatzPosDens.FiniteTransfer.TransferEstimate

/-!
# Fixed binary time: transfer operators and Lemma 0

The binary analogue of Lau §3–4:

* `bresMap v k : G_k → G_{k+d}`, `z ↦ [bwt v]·z̃ + [boff v]` (injective: `bwt v` is `3^d` times
  a `3`-adic unit), the binary analogue of upstream `residueMap`.
* `btransfer v g` (`(T_v g)(σ_v z) = bwt v · g z`) and its lift `bT Q k v g : G_Q → ℝ`
  (zero when `k + d(v) > Q`, so that no membership proof is threaded through sums).
* `bT_intCast`: at an integer `n`, `bT Q k v g [n] = bwt v · g [bsrc v n]` if `v` is valid at `n`,
  and `0` otherwise (Lau (3.7); holds at even `n` too).
* `refDensity_eq_binary`: the one-step binary stationarity `ρ_Q(y) = T_1 ρ_{Q-1}(y) + T_0 ρ_Q(y)`
  (from the upstream recursion `refLaw_succ`: split the letter `a = 1` from `a ≥ 2`).
* `sum_bT_refDensity_le`, `residueAvg_sum_bT_refDensity`: for a finite prefix-free binary family,
  `∑_v T_v ρ_{Q-d(v)} ≤ ρ_Q` with average deficit `1 - mass V`.
* `lemma0`: `⟨|∑_{v∈V} T_{v,Q} ρ_k - ρ_m ∘ π|⟩_Q ≤ 𝔐(k) + 𝔐(m) + (1 - mass V)`,
  using the upstream mixing bound `residueAvg_abs_refDensity_sub_le_of_two_pow_le` verbatim.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-! ## Words of a given length, mass, prefix-freeness -/

/-- All binary words of length `n`. -/
def allWords : ℕ → Finset BWord
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset Bool) ×ˢ allWords n).image (fun p => p.1 :: p.2)

theorem mem_allWords {n : ℕ} {v : BWord} : v ∈ allWords n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [allWords]
  | succ n ih =>
    cases v with
    | nil => simp [allWords]
    | cons b w => simp [allWords, ih]

theorem card_allWords (n : ℕ) : (allWords n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [allWords, card_image_of_injective _ hinj, card_product, card_univ, Fintype.card_bool, ih,
      pow_succ]
    ring

/-- The words of length `N` extending `v` are `v ++ w`, `|w| = N - |v|`. -/
theorem card_filter_prefix {v : BWord} {N : ℕ} (h : v.length ≤ N) :
    ((allWords N).filter (fun u => v <+: u)).card = 2 ^ (N - v.length) := by
  have e : (allWords N).filter (fun u => v <+: u) =
      (allWords (N - v.length)).image (fun w => v ++ w) := by
    ext u
    simp only [mem_filter, mem_allWords, mem_image]
    constructor
    · rintro ⟨hu, t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      simp only [List.length_append] at hu
      omega
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by simp only [List.length_append]; omega, List.prefix_append _ _⟩
  rw [e, card_image_of_injective _ (fun a b hab => List.append_cancel_left hab), card_allWords]

/-- The mass `∑_{v ∈ V} 2^{-|v|}` of a finite binary family. -/
noncomputable def bmass (V : Finset BWord) : ℝ := ∑ v ∈ V, ((2 : ℝ) ^ v.length)⁻¹

/-- Prefix-freeness of a finite binary family. -/
def BPrefixFree (V : Finset BWord) : Prop := ∀ u ∈ V, ∀ v ∈ V, u <+: v → u = v

/-- Mass as a proportion of extensions: for a prefix-free `V` of words of length `≤ N`,
`mass V = #{u ∈ {0,1}^N : some v ∈ V is a prefix of u} / 2^N`. -/
theorem bmass_eq_card_ext {V : Finset BWord} (hV : BPrefixFree V) {N : ℕ}
    (hN : ∀ v ∈ V, v.length ≤ N) :
    bmass V = ((allWords N).filter (fun u => ∃ v ∈ V, v <+: u)).card / (2 : ℝ) ^ N := by
  have hfil : (allWords N).filter (fun u => ∃ v ∈ V, v <+: u) =
      V.biUnion (fun v => (allWords N).filter (fun u => v <+: u)) := by
    ext u
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hu, v, hv, hvu⟩
      exact ⟨v, hv, hu, hvu⟩
    · rintro ⟨v, hv, hu, hvu⟩
      exact ⟨hu, v, hv, hvu⟩
  rw [hfil, card_biUnion]
  · rw [Nat.cast_sum, sum_div, bmass]
    refine sum_congr rfl fun v hv => ?_
    rw [card_filter_prefix (hN v hv)]
    have h2 : (2 : ℝ) ^ N = 2 ^ (N - v.length) * 2 ^ v.length := by
      rw [← pow_add, Nat.sub_add_cancel (hN v hv)]
    rw [h2]
    push_cast
    field_simp
  · intro v hv v' hv' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro u hu hu'
    simp only [mem_filter] at hu hu'
    rcases List.prefix_or_prefix_of_prefix hu.2 hu'.2 with h | h
    · exact hne (hV v hv v' hv' h)
    · exact hne (hV v' hv' v hv h).symm

/-- Kraft: a prefix-free family has mass at most `1`. -/
theorem bmass_le_one {V : Finset BWord} (hV : BPrefixFree V) : bmass V ≤ 1 := by
  rw [bmass_eq_card_ext hV (N := V.sup List.length) (fun v hv => le_sup hv),
    div_le_one (by positivity)]
  have := card_filter_le (allWords (V.sup List.length)) (fun u => ∃ v ∈ V, v <+: u)
  rw [card_allWords] at this
  exact_mod_cast this

/-- A family of words of one fixed length is prefix-free. -/
theorem bPrefixFree_of_length {V : Finset BWord} {n : ℕ} (hV : ∀ v ∈ V, v.length = n) :
    BPrefixFree V := by
  intro u hu v hv huv
  exact huv.eq_of_length (by rw [hV u hu, hV v hv])

/-! ## The binary residue map and transfer -/

theorem bwt_mem_dyadic (v : BWord) : bwt v ∈ dyadicRationals := by
  have h := intCast_div_two_pow_mem ((3 : ℤ) ^ ones v) v.length
  push_cast at h
  exact h

theorem boff_mem_dyadic (v : BWord) : boff v ∈ dyadicRationals := by
  obtain ⟨m, hm⟩ := boff_mul_two_pow v
  have h := intCast_div_two_pow_mem m v.length
  rwa [← hm, mul_div_cancel_right₀ _ (by positivity)] at h

/-- The residue map `σ_v(z) = [bwt v]_{k+d} z̃ + [boff v]_{k+d}` : `G_k → G_{k+d(v)}`. -/
noncomputable def bresMap (v : BWord) (k : ℕ) (z : ResidueGroup k) : ResidueGroup (k + ones v) :=
  dyadicRed (k + ones v) ⟨bwt v, bwt_mem_dyadic v⟩ * (z.val : ResidueGroup _) +
    dyadicRed (k + ones v) ⟨boff v, boff_mem_dyadic v⟩

/-- The binary transfer `(T_v g)(y) = bwt v · ∑_{σ_v z = y} g z`. -/
noncomputable def btransfer (v : BWord) {k : ℕ} (g : ResidueGroup k → ℝ)
    (y : ResidueGroup (k + ones v)) : ℝ :=
  (bwt v : ℝ) * ∑ z with bresMap v k z = y, g z

/-- The lifted binary transfer `T_{v,Q} g` on `G_Q` (zero if `k + d(v) > Q`). -/
noncomputable def bT (Q k : ℕ) (v : BWord) (g : ResidueGroup k → ℝ) (y : ResidueGroup Q) : ℝ :=
  if h : k + ones v ≤ Q then btransfer v g (residueReduction h y) else 0

/-- `[bwt v]_k = 3^d · (2⁻¹)^|v|`. -/
theorem dyadicRed_bwt (k : ℕ) (v : BWord) :
    dyadicRed k ⟨bwt v, bwt_mem_dyadic v⟩ = (3 : ResidueGroup k) ^ ones v * 2⁻¹ ^ v.length := by
  have h := dyadicRed_div_two_pow k (3 ^ ones v) v.length
  have e : (⟨bwt v, bwt_mem_dyadic v⟩ : dyadicRationals) =
      ⟨((3 ^ ones v : ℤ) : ℚ) / 2 ^ v.length, intCast_div_two_pow_mem _ _⟩ :=
    Subtype.ext (show bwt v = ((3 ^ ones v : ℤ) : ℚ) / 2 ^ v.length by simp [bwt])
  rw [e, h]
  push_cast
  ring

/-- `[boff v]_k = m · (2⁻¹)^|v|` for `m = 2^|v| boff v`. -/
theorem dyadicRed_boff (k : ℕ) (v : BWord) {m : ℤ} (hm : boff v * 2 ^ v.length = m) :
    dyadicRed k ⟨boff v, boff_mem_dyadic v⟩ = (m : ResidueGroup k) * 2⁻¹ ^ v.length := by
  have e : (⟨boff v, boff_mem_dyadic v⟩ : dyadicRationals) =
      ⟨(m : ℚ) / 2 ^ v.length, intCast_div_two_pow_mem _ _⟩ :=
    Subtype.ext (show boff v = (m : ℚ) / 2 ^ v.length by rw [← hm]; field_simp)
  rw [e, dyadicRed_div_two_pow]

theorem bresMap_injective (v : BWord) (k : ℕ) : Function.Injective (bresMap v k) := by
  intro z z' h
  rw [bresMap, bresMap, add_left_inj, dyadicRed_bwt] at h
  have h2 : (2 : ResidueGroup (k + ones v)) ^ v.length * 2⁻¹ ^ v.length = 1 :=
    two_pow_mul_inv_two_pow _ _
  have h3 : ((3 ^ ones v * z.val : ℕ) : ResidueGroup (k + ones v)) =
      ((3 ^ ones v * z'.val : ℕ) : ResidueGroup (k + ones v)) := by
    push_cast
    linear_combination (2 : ResidueGroup (k + ones v)) ^ v.length * h -
      3 ^ ones v * ((z.val : ResidueGroup (k + ones v)) - z'.val) * h2
  rw [ZMod.natCast_eq_natCast_iff, pow_add, mul_comm (3 ^ k)] at h3
  exact ZMod.val_injective _ <| (Nat.ModEq.mul_left_cancel' (by positivity) h3).eq_of_lt_of_lt
    (ZMod.val_lt z) (ZMod.val_lt z')

/-- `σ_v(z) - [n] = 2^{-|v|} [3^d z̃ + m - 2^|v| n]`, `m = 2^|v| boff v`. -/
theorem bresMap_sub_intCast (v : BWord) (k : ℕ) (z : ResidueGroup k) (n : ℤ) {m : ℤ}
    (hm : boff v * 2 ^ v.length = m) :
    bresMap v k z - (n : ResidueGroup (k + ones v)) =
      2⁻¹ ^ v.length * ((3 ^ ones v * (z.val : ℤ) + m - 2 ^ v.length * n : ℤ) :
        ResidueGroup (k + ones v)) := by
  rw [bresMap, dyadicRed_bwt, dyadicRed_boff _ _ hm]
  have h2 := two_pow_mul_inv_two_pow (k + ones v) v.length
  push_cast
  linear_combination (n : ResidueGroup (k + ones v)) * h2

/-- **The fiber over an integer**: `σ_v(z) = [n]` iff `v` is valid at `n` and `z = [src(v, n)]`. -/
theorem bresMap_eq_intCast_iff (v : BWord) (k : ℕ) (n : ℤ) (z : ResidueGroup k) :
    bresMap v k z = (n : ResidueGroup (k + ones v)) ↔
      BValid n v ∧ ((bsrc v n).num : ResidueGroup k) = z := by
  obtain ⟨m, hm⟩ := boff_mul_two_pow v
  have hX : (2 ^ v.length * n - m : ℚ) = 3 ^ ones v * bsrc v n := by
    have h := affine_identity v n
    rw [← hm, ← bwt_mul_two_pow v]
    linear_combination (2 : ℚ) ^ v.length * h
  have hunit : IsUnit ((2 : ResidueGroup (k + ones v))⁻¹ ^ v.length) := by
    refine IsUnit.pow _ ?_
    refine IsUnit.of_mul_eq_one (2 : ResidueGroup (k + ones v)) ?_
    rw [mul_comm]
    exact ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup _)
  rw [← sub_eq_zero, bresMap_sub_intCast v k z n hm, hunit.mul_right_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨c, hc⟩
    rw [pow_add] at hc
    have hXs : (2 ^ v.length * n - m : ℤ) = 3 ^ ones v * ((z.val : ℤ) - 3 ^ k * c) := by
      linear_combination (-1 : ℤ) * hc
    have hsrc : bsrc v n = (((z.val : ℤ) - 3 ^ k * c : ℤ) : ℚ) := by
      have h3 : (3 : ℚ) ^ ones v ≠ 0 := by positivity
      apply mul_left_cancel₀ h3
      rw [← hX]
      exact_mod_cast hXs
    refine ⟨bvalid_iff_exists_int.2 ⟨_, hsrc⟩, ?_⟩
    rw [hsrc, Rat.num_intCast]
    push_cast
    rw [three_pow_self_residueGroup, zero_mul, sub_zero, ZMod.natCast_zmod_val]
  · rintro ⟨hval, hz⟩
    obtain ⟨s, hs⟩ := bvalid_iff_exists_int.1 hval
    rw [hs, Rat.num_intCast] at hz
    have hdk : (3 : ℤ) ^ k ∣ (z.val : ℤ) - s := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub s (z.val : ℤ) (3 ^ k)).1 (by rw [hz]; simp)
      exact_mod_cast this
    obtain ⟨c, hc⟩ := hdk
    have hXs : (2 ^ v.length * n - m : ℤ) = 3 ^ ones v * s := by
      have : (2 ^ v.length * n - m : ℚ) = 3 ^ ones v * s := by rw [hX, hs]
      exact_mod_cast this
    refine ⟨c, ?_⟩
    rw [pow_add]
    linear_combination (3 : ℤ) ^ ones v * hc - hXs

/-- **Evaluation at integers** (Lau (3.7), binary form, every integer `n`). -/
theorem bT_intCast {Q k : ℕ} {v : BWord} (h : k + ones v ≤ Q) (g : ResidueGroup k → ℝ) (n : ℤ) :
    bT Q k v g (n : ResidueGroup Q) =
      if BValid n v then (bwt v : ℝ) * g ((bsrc v n).num : ResidueGroup k) else 0 := by
  rw [bT, dif_pos h, residueReduction_intCast, btransfer]
  split_ifs with hv
  · have hs : (univ.filter fun z => bresMap v k z = (n : ResidueGroup (k + ones v))) =
        {((bsrc v n).num : ResidueGroup k)} := by
      ext z
      simp [bresMap_eq_intCast_iff, hv, eq_comm]
    rw [hs, sum_singleton]
  · rw [sum_eq_zero fun z hz => absurd ((bresMap_eq_intCast_iff v k n z).1
      (mem_filter.1 hz).2).1 hv, mul_zero]

/-- Changing the inner level: `T_{v,Q} g = T_{v,Q} (g ∘ π_{k',k})` for `k ≤ k'`,
`k' + d(v) ≤ Q` (the preimage at level `k'` reduces to the preimage at level `k`). -/
theorem bT_comp_reduction {Q k k' : ℕ} {v : BWord} (hkk : k ≤ k') (h : k' + ones v ≤ Q)
    (g : ResidueGroup k → ℝ) :
    bT Q k v g = bT Q k' v (g ∘ residueReduction hkk) := by
  funext y
  have hy : y = ((y.val : ℤ) : ResidueGroup Q) := by simp
  rw [hy, bT_intCast (by omega) g, bT_intCast h]
  simp only [Function.comp_apply, residueReduction_intCast]

theorem bT_nonneg {Q k : ℕ} {v : BWord} {g : ResidueGroup k → ℝ} (hg : 0 ≤ g) :
    0 ≤ bT Q k v g := by
  intro y
  simp only [bT, btransfer]
  split_ifs
  · exact mul_nonneg (by exact_mod_cast (bwt_pos v).le) (sum_nonneg fun z _ => hg z)
  · exact le_rfl

theorem bT_sub {Q k : ℕ} (v : BWord) (f g : ResidueGroup k → ℝ) :
    bT Q k v (f - g) = bT Q k v f - bT Q k v g := by
  funext y
  simp only [bT, btransfer, Pi.sub_apply]
  split_ifs
  · rw [sum_sub_distrib, mul_sub]
  · ring

theorem sum_btransfer (v : BWord) {k : ℕ} (g : ResidueGroup k → ℝ) :
    ∑ y, btransfer v g y = (bwt v : ℝ) * ∑ z, g z := by
  simp only [btransfer, ← mul_sum]
  congr 1
  exact sum_fiberwise univ (bresMap v k) g

theorem abs_btransfer (v : BWord) {k : ℕ} (g : ResidueGroup k → ℝ)
    (y : ResidueGroup (k + ones v)) :
    |btransfer v g y| = btransfer v (fun z => |g z|) y := by
  rw [btransfer, btransfer, abs_mul, abs_of_nonneg (by exact_mod_cast (bwt_pos v).le)]
  congr 1
  by_cases hy : ∃ z, bresMap v k z = y
  · obtain ⟨z, rfl⟩ := hy
    have hs : ({x | bresMap v k x = bresMap v k z} : Finset (ResidueGroup k)) = {z} := by
      ext x
      simp [(bresMap_injective v k).eq_iff]
    rw [hs, sum_singleton, sum_singleton]
  · push Not at hy
    have hs : ({x | bresMap v k x = y} : Finset (ResidueGroup k)) = ∅ := by
      ext x
      simp [hy x]
    rw [hs, sum_empty, sum_empty, abs_zero]

/-- `⟨T_{v,Q} g⟩_Q = 2^{-|v|} ⟨g⟩_k`. -/
theorem residueAvg_bT {Q k : ℕ} {v : BWord} (h : k + ones v ≤ Q) (g : ResidueGroup k → ℝ) :
    residueAvg Q (bT Q k v g) = ((2 : ℝ) ^ v.length)⁻¹ * residueAvg k g := by
  have e : bT Q k v g = btransfer v g ∘ residueReduction h := by
    funext y
    simp only [bT, dif_pos h, Function.comp_apply]
  rw [e, residueAvg_comp_residueReduction, residueAvg, residueAvg, sum_btransfer, bwt, zpow_neg,
    zpow_neg, zpow_natCast, zpow_natCast]
  push_cast
  rw [pow_add]
  field_simp

/-- `⟨|T_{v,Q} g|⟩_Q = 2^{-|v|} ⟨|g|⟩_k` (Lau (3.6), binary form). -/
theorem residueAvg_abs_bT {Q k : ℕ} {v : BWord} (h : k + ones v ≤ Q) (g : ResidueGroup k → ℝ) :
    residueAvg Q (fun y => |bT Q k v g y|) =
      ((2 : ℝ) ^ v.length)⁻¹ * residueAvg k (fun z => |g z|) := by
  have e : (fun y => |bT Q k v g y|) = bT Q k v (fun z => |g z|) := by
    funext y
    simp only [bT, dif_pos h, abs_btransfer]
  rw [e, residueAvg_bT h]

/-! ## Binary stationarity -/

theorem refStep_succ (q a : ℕ) (z : ResidueGroup q) :
    refStep q (a + 1) z = refStep q a z * 2⁻¹ := by
  rw [refStep_eq, refStep_eq]
  ring

theorem refStep_succ_eq_iff (q a : ℕ) (z : ResidueGroup q) (y : ResidueGroup (q + 1)) :
    refStep q (a + 1) z = y ↔ refStep q a z = 2 * y := by
  rw [refStep_succ]
  have h2 : (2 : ResidueGroup (q + 1)) * 2⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup _)
  constructor
  · intro h
    rw [← h]
    linear_combination (-(refStep q a z)) * h2
  · intro h
    rw [h]
    linear_combination y * h2

/-- The reference law splits off its first letter: `μ_{q+1}(y) = ½ ∑_{S_1 z = y} μ_q(z) +
½ μ_{q+1}(2y)`. -/
theorem refLaw_succ_binary (q : ℕ) (y : ResidueGroup (q + 1)) :
    refLaw (q + 1) y = 2⁻¹ * ∑ z ∈ univ.filter (fun z => refStep q 1 z = y), refLaw q z +
      2⁻¹ * refLaw (q + 1) (2 * y) := by
  rw [refLaw_succ_apply q (2 * y), ← ENNReal.tsum_mul_left]
  conv_lhs => rw [refLaw_succ_apply q y, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · simp
  · apply tsum_congr
    intro a
    have hf : univ.filter (fun z => refStep q (a + 1 + 1) z = y) =
        univ.filter (fun z => refStep q (a + 1) z = 2 * y) := by
      ext z
      simp [refStep_succ_eq_iff]
    rw [hf, pow_succ (2⁻¹ : ENNReal) (a + 1)]
    ring

/-- `ρ_{q+1}(y) = (3/2) ∑_{S_1 z = y} ρ_q(z) + ½ ρ_{q+1}(2y)`. -/
theorem refDensity_succ_binary (q : ℕ) (y : ResidueGroup (q + 1)) :
    refDensity (q + 1) y = 3 / 2 * ∑ z ∈ univ.filter (fun z => refStep q 1 z = y),
      refDensity q z + 1 / 2 * refDensity (q + 1) (2 * y) := by
  have hfin : ∀ z, refLaw q z ≠ ⊤ := refLaw_ne_top q
  have hsum : ∑ z ∈ univ.filter (fun z => refStep q 1 z = y), refLaw q z ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun z _ => hfin z
  simp only [refDensity]
  rw [refLaw_succ_binary, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hsum)
    (ENNReal.mul_ne_top (by simp) (refLaw_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun z _ => hfin z), ← Finset.mul_sum]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [pow_succ]
  ring

/-- The residue map with an explicit target level `K` (`= k + d(v)`). -/
noncomputable def bresMapAt (v : BWord) (k K : ℕ) (z : ResidueGroup k) : ResidueGroup K :=
  dyadicRed K ⟨bwt v, bwt_mem_dyadic v⟩ * (z.val : ResidueGroup _) +
    dyadicRed K ⟨boff v, boff_mem_dyadic v⟩

theorem bresMapAt_eq_intCast_iff (v : BWord) {k K : ℕ} (hK : K = k + ones v) (n : ℤ)
    (z : ResidueGroup k) :
    bresMapAt v k K z = (n : ResidueGroup K) ↔
      BValid n v ∧ ((bsrc v n).num : ResidueGroup k) = z := by
  subst hK
  exact bresMap_eq_intCast_iff v k n z

/-- The first Syracuse letter is the binary word `[true]`. -/
theorem refStep_one_eq (q : ℕ) (z : ResidueGroup q) :
    refStep q 1 z = bresMapAt [true] q (q + 1) z := by
  rw [refStep_eq, bresMapAt, dyadicRed_bwt, dyadicRed_boff (m := 1) _ _ (by norm_num [boff])]
  simp only [ones, List.count_singleton_self, List.length_singleton, pow_one, Int.cast_one]
  ring

theorem refStep_one_eq_intCast_iff (q : ℕ) (n : ℤ) (z : ResidueGroup q) :
    refStep q 1 z = (n : ResidueGroup (q + 1)) ↔
      BValid n [true] ∧ ((bsrc [true] n).num : ResidueGroup q) = z := by
  rw [refStep_one_eq]
  exact bresMapAt_eq_intCast_iff [true] (by simp [ones]) n z

/-- **One-step binary stationarity** `ρ_Q = T_{1} ρ_{Q-1} + T_{0} ρ_Q` (`1 ≤ Q`), i.e.
`ρ_Q(y) = (3/2) ∑_{(3x̃+1)/2 = y} ρ_{Q-1}(x) + ½ ρ_Q(2y)`. From `refLaw_succ`: the letters
`a ≥ 2` of the geometric recursion at `y` are the letters `a - 1 ≥ 1` at `2y`, halved. -/
theorem refDensity_eq_binary {Q : ℕ} (hQ : 1 ≤ Q) (y : ResidueGroup Q) :
    refDensity Q y = bT Q (Q - 1) [true] (refDensity (Q - 1)) y +
      bT Q Q [false] (refDensity Q) y := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, ((n : ResidueGroup (q + 1))) = y := ⟨y.val, by simp⟩
  rw [refDensity_succ_binary, bT_intCast (by simp [ones]) _ n, bT_intCast (by simp [ones]) _ n]
  congr 1
  · by_cases hv : BValid (n : ℚ) [true]
    · have hs : univ.filter (fun z => refStep q 1 z = (n : ResidueGroup (q + 1))) =
          {((bsrc [true] n).num : ResidueGroup q)} := by
        ext z
        simp [refStep_one_eq_intCast_iff, hv, eq_comm]
      rw [hs, sum_singleton, if_pos hv]
      norm_num [bwt, ones]
    · rw [sum_eq_zero fun z hz => absurd ((refStep_one_eq_intCast_iff q n z).1
        (mem_filter.1 hz).2).1 hv, if_neg hv, mul_zero]
  · have hb : bsrc [false] (n : ℚ) = ((2 * n : ℤ) : ℚ) := by simp [bsrc, bstep]
    have hv : BValid (n : ℚ) [false] := bvalid_iff_exists_int.2 ⟨_, hb⟩
    rw [if_pos hv, hb, Rat.num_intCast]
    norm_num [bwt, ones]

theorem bT_nil_self {Q : ℕ} (g : ResidueGroup Q → ℝ) (y : ResidueGroup Q) :
    bT Q Q [] g y = g y := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, ((n : ResidueGroup Q)) = y := ⟨y.val, by simp⟩
  have hv : BValid (n : ℚ) [] := bvalid_iff_exists_int.2 ⟨n, by simp [bsrc]⟩
  rw [bT_intCast (by simp) g n, if_pos hv]
  simp [bsrc]

/-- **Composition**: `T_{b v} = T_b ∘ T_v` (lifted, `K = k + d(v)`). -/
theorem bT_cons {Q K k : ℕ} (b : Bool) (v : BWord) (hK : K = k + ones v) (hQ : K + ones [b] ≤ Q)
    (g : ResidueGroup k → ℝ) (y : ResidueGroup Q) :
    bT Q k (b :: v) g y = bT Q K [b] (bT K k v g) y := by
  subst hK
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, ((n : ResidueGroup Q)) = y := ⟨y.val, by simp⟩
  have hones : ones (b :: v) = ones [b] + ones v := by
    rw [show b :: v = [b] ++ v from rfl, ones_append]
  rw [bT_intCast (by omega) g n, bT_intCast hQ _ n]
  have happ : BValid (n : ℚ) (b :: v) ↔ BValid (n : ℚ) [b] ∧ BValid (bsrc [b] n) v :=
    bvalid_append_iff (u := [b]) (v := v)
  by_cases h1 : BValid (n : ℚ) [b]
  · obtain ⟨m, hm⟩ := bvalid_iff_exists_int.1 h1
    rw [if_pos h1, hm, Rat.num_intCast, bT_intCast le_rfl g m]
    have hsrc : bsrc (b :: v) (n : ℚ) = bsrc v (m : ℚ) := by
      rw [show b :: v = [b] ++ v from rfl, bsrc_append, hm]
    rw [hm] at happ
    by_cases h2 : BValid (m : ℚ) v
    · rw [if_pos (happ.2 ⟨h1, h2⟩), if_pos h2, hsrc, show b :: v = [b] ++ v from rfl, bwt_append]
      push_cast
      ring
    · rw [if_neg (fun h => h2 (happ.1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (happ.1 h).1), if_neg h1]

theorem bT_sum {Q k : ℕ} (v : BWord) {ι : Type*} (s : Finset ι) (f : ι → ResidueGroup k → ℝ)
    (y : ResidueGroup Q) :
    bT Q k v (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, bT Q k v (f i) y := by
  simp only [bT, btransfer]
  split_ifs
  · rw [sum_comm, mul_sum]
  · simp

theorem bT_mono {Q k : ℕ} (v : BWord) {f g : ResidueGroup k → ℝ} (hfg : ∀ z, f z ≤ g z)
    (y : ResidueGroup Q) : bT Q k v f y ≤ bT Q k v g y := by
  simp only [bT, btransfer]
  split_ifs
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hfg z)
      (by exact_mod_cast (bwt_pos v).le)
  · exact le_rfl

theorem bT_false_le (Q : ℕ) (y : ResidueGroup Q) :
    bT Q Q [false] (refDensity Q) y ≤ refDensity Q y := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, ((n : ResidueGroup 0)) = y := ⟨y.val, by simp⟩
    rw [bT_intCast (by simp [ones]) _ n]
    have h1 : ∀ z : ResidueGroup 0, refDensity 0 z = 1 := fun z => by simp [refDensity]
    split_ifs <;> norm_num [h1, bwt, ones]
  · have h := refDensity_eq_binary hQ y
    have h0 : (0 : ℝ) ≤ bT Q (Q - 1) [true] (refDensity (Q - 1)) y :=
      bT_nonneg (fun z => refDensity_nonneg (Q - 1) z) y
    linarith

theorem eq_singleton_nil_of_mem {V : Finset BWord} (hV : BPrefixFree V) (h : [] ∈ V) :
    V = {[]} := by
  ext u
  simp only [mem_singleton]
  constructor
  · intro hu
    exact (hV [] h u hu List.nil_prefix).symm
  · rintro rfl
    exact h

theorem eq_cons_tail_of_head? {v : BWord} {b : Bool} (h : v.head? = some b) : v = b :: v.tail := by
  cases v with
  | nil => simp at h
  | cons c v => simp only [List.head?_cons, Option.some.injEq] at h; rw [h]; rfl

theorem sum_bT_refDensity_le_aux (N : ℕ) : ∀ (V : Finset BWord), BPrefixFree V →
    (∀ v ∈ V, v.length ≤ N) → ∀ (Q : ℕ), (∀ v ∈ V, ones v ≤ Q) → ∀ y : ResidueGroup Q,
    ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y ≤ refDensity Q y := by
  induction N with
  | zero =>
    intro V hV hN Q hQ y
    by_cases h : [] ∈ V
    · rw [eq_singleton_nil_of_mem hV h, sum_singleton]
      exact (bT_nil_self _ y).le
    · have hV0 : ∀ v ∈ V, False := fun v hv => h (by
        have := List.length_eq_zero_iff.1 (Nat.le_zero.1 (hN v hv))
        rw [← this]
        exact hv)
      rw [sum_eq_zero (fun v hv => (hV0 v hv).elim)]
      exact refDensity_nonneg _ _
  | succ N ih =>
    intro V hV hN Q hQ y
    by_cases h : [] ∈ V
    · rw [eq_singleton_nil_of_mem hV h, sum_singleton]
      exact (bT_nil_self _ y).le
    have part : ∀ b : Bool, ∀ S ⊆ V, (∀ v ∈ S, v = b :: v.tail) →
        ∑ v ∈ S, bT Q (Q - ones v) v (refDensity (Q - ones v)) y ≤
          bT Q (Q - ones [b]) [b] (refDensity (Q - ones [b])) y := by
      intro b S hSV hSb
      have hones : ∀ u : BWord, ones (b :: u) = ones [b] + ones u := fun u => by
        rw [show b :: u = [b] ++ u from rfl, ones_append]
      have hmem : ∀ u ∈ S.image List.tail, b :: u ∈ V := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
        rw [← hSb v hv]
        exact hSV hv
      have hinj : ∀ v ∈ S, ∀ w ∈ S, v.tail = w.tail → v = w := by
        intro v hv w hw hvw
        rw [hSb v hv, hSb w hw, hvw]
      have hPF : BPrefixFree (S.image List.tail) := by
        intro u hu u' hu' hpre
        have := hV _ (hmem u hu) _ (hmem u' hu') ((List.prefix_cons_inj b).2 hpre)
        exact List.cons_injective this
      have hlen : ∀ u ∈ S.image List.tail, u.length ≤ N := by
        intro u hu
        have := hN _ (hmem u hu)
        simp only [List.length_cons] at this
        omega
      have hQb : ∀ u ∈ S.image List.tail, ones u ≤ Q - ones [b] := by
        intro u hu
        have := hQ _ (hmem u hu)
        rw [hones] at this
        omega
      have hterm : ∀ u ∈ S.image List.tail,
          bT Q (Q - ones (b :: u)) (b :: u) (refDensity (Q - ones (b :: u))) y =
            bT Q (Q - ones [b]) [b] (bT (Q - ones [b]) (Q - ones [b] - ones u) u
              (refDensity (Q - ones [b] - ones u))) y := by
        intro u hu
        have hle := hQ _ (hmem u hu)
        have h1 := hones u
        rw [bT_cons b u (K := Q - ones [b]) (by omega) (by omega)]
        rw [show Q - ones (b :: u) = Q - ones [b] - ones u by omega]
      calc ∑ v ∈ S, bT Q (Q - ones v) v (refDensity (Q - ones v)) y
          = ∑ v ∈ S, bT Q (Q - ones (b :: v.tail)) (b :: v.tail)
              (refDensity (Q - ones (b :: v.tail))) y :=
            sum_congr rfl fun v hv => by rw [← hSb v hv]
        _ = ∑ u ∈ S.image List.tail, bT Q (Q - ones (b :: u)) (b :: u)
              (refDensity (Q - ones (b :: u))) y :=
            (sum_image (f := fun u => bT Q (Q - ones (b :: u)) (b :: u)
              (refDensity (Q - ones (b :: u))) y) hinj).symm
        _ = ∑ u ∈ S.image List.tail, bT Q (Q - ones [b]) [b] (bT (Q - ones [b])
              (Q - ones [b] - ones u) u (refDensity (Q - ones [b] - ones u))) y :=
            sum_congr rfl hterm
        _ = bT Q (Q - ones [b]) [b] (fun z => ∑ u ∈ S.image List.tail, bT (Q - ones [b])
              (Q - ones [b] - ones u) u (refDensity (Q - ones [b] - ones u)) z) y :=
            (bT_sum _ _ _ y).symm
        _ ≤ bT Q (Q - ones [b]) [b] (refDensity (Q - ones [b])) y :=
            bT_mono _ (fun z => ih _ hPF hlen _ hQb z) y
    have ht := part true (V.filter (fun v => v.head? = some true)) (filter_subset _ _)
      (fun v hv => eq_cons_tail_of_head? (mem_filter.1 hv).2)
    have hf := part false (V.filter (fun v => ¬ v.head? = some true)) (filter_subset _ _)
      (fun v hv => by
        obtain ⟨hvV, hvh⟩ := mem_filter.1 hv
        apply eq_cons_tail_of_head?
        cases v with
        | nil => exact absurd hvV h
        | cons c v =>
          cases c
          · rfl
          · exact absurd rfl hvh)
    rw [← sum_filter_add_sum_filter_not V (fun v => v.head? = some true)]
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
    · subst hQ0
      have ht0 : ∑ v ∈ V.filter (fun v => v.head? = some true),
          bT 0 (0 - ones v) v (refDensity (0 - ones v)) y = 0 := by
        refine sum_eq_zero fun v hv => ?_
        obtain ⟨hvV, hvh⟩ := mem_filter.1 hv
        have h1 := hQ v hvV
        rw [eq_cons_tail_of_head? hvh] at h1
        simp [ones] at h1
      have hf' : _ ≤ bT 0 0 [false] (refDensity 0) y := hf
      rw [ht0, zero_add]
      exact hf'.trans (bT_false_le 0 y)
    · have ht' : _ ≤ bT Q (Q - 1) [true] (refDensity (Q - 1)) y := ht
      have hf' : _ ≤ bT Q Q [false] (refDensity Q) y := hf
      have := refDensity_eq_binary hQ1 y
      linarith

/-- **Family stationarity, pointwise.** For a finite prefix-free binary family with
`d(v) ≤ Q`: `∑_v T_{v,Q} ρ_{Q-d(v)} ≤ ρ_Q` (induction on the longest word, splitting the first
letter with `refDensity_eq_binary`). -/
theorem sum_bT_refDensity_le {V : Finset BWord} (hV : BPrefixFree V) {Q : ℕ}
    (hVQ : ∀ v ∈ V, ones v ≤ Q) (y : ResidueGroup Q) :
    ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y ≤ refDensity Q y :=
  sum_bT_refDensity_le_aux (V.sup List.length) V hV (fun v hv => le_sup hv) Q hVQ y

/-- **Family stationarity, average.** `⟨∑_v T_{v,Q} ρ_{Q-d(v)}⟩_Q = mass V`. -/
theorem residueAvg_sum_bT_refDensity (V : Finset BWord) {Q : ℕ} (hVQ : ∀ v ∈ V, ones v ≤ Q) :
    residueAvg Q (fun y => ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) =
      bmass V := by
  rw [residueAvg_sum, bmass]
  refine sum_congr rfl fun v hv => ?_
  rw [residueAvg_bT (by have := hVQ v hv; omega), residueAvg_refDensity, mul_one]

/-- **Lemma 0**: for a finite prefix-free binary family `V`, `n₀ ≤ k`,
`k + d(v) ≤ Q` on `V`, and `n₀ ≤ m ≤ Q`,
`⟨|∑_{v∈V} T_{v,Q} ρ_k - ρ_m ∘ π_{Q,m}|⟩_Q ≤ 𝔐_ι(k) + 𝔐_ι(m) + (1 - mass V)`.
Proof as `residueAvg_abs_sum_liftedTransfer_sub_le_of_mxGateLevel_le`, with
`bT_comp_reduction`, `residueAvg_abs_bT`, the two stationarity lemmas and
`residueAvg_abs_refDensity_sub_le_of_two_pow_le`. -/
theorem lemma0 (ι : FIndex) {V : Finset BWord} (hV : BPrefixFree V) {k Q m : ℕ}
    (hk : mxGateLevel ≤ k) (hVQ : ∀ v ∈ V, k + ones v ≤ Q) (hm : mxGateLevel ≤ m) (hmQ : m ≤ Q) :
    residueAvg Q (fun y => |∑ v ∈ V, bT Q k v (refDensity k) y -
        refDensity m (residueReduction hmQ y)|) ≤
      mxProfile ι k + mxProfile ι m + (1 - bmass V) := by
  have hdQ : ∀ v ∈ V, ones v ≤ Q := fun v hv => le_of_add_le_right (hVQ v hv)
  have hkd : ∀ v ∈ V, k ≤ Q - ones v := fun v hv => by have := hVQ v hv; omega
  have hb1 : bmass V ≤ 1 := bmass_le_one hV
  have hMk : 0 ≤ mxProfile ι k := by
    refine mxProfile_nonneg ι ?_
    have : 1 ≤ k := le_trans (by rw [mxGateLevel_def]; exact Nat.one_le_two_pow) hk
    exact_mod_cast this
  set D : BWord → ResidueGroup Q → ℝ := fun v y => bT Q k v (refDensity k) y -
      bT Q (Q - ones v) v (refDensity (Q - ones v)) y with hD
  have hpt : ∀ y, |∑ v ∈ V, bT Q k v (refDensity k) y - refDensity m (residueReduction hmQ y)| ≤
      ∑ v ∈ V, |D v y| + (refDensity Q y -
        ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) +
        |refDensity Q y - refDensity m (residueReduction hmQ y)| := by
    intro y
    have hP := sum_bT_refDensity_le hV hdQ y
    have e : ∑ v ∈ V, bT Q k v (refDensity k) y - refDensity m (residueReduction hmQ y) =
        ∑ v ∈ V, D v y + (∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y -
          refDensity Q y) + (refDensity Q y - refDensity m (residueReduction hmQ y)) := by
      simp only [hD, sum_sub_distrib]
      ring
    rw [e]
    have h1 := abs_sum_le_sum_abs (fun v => D v y) V
    have h2 := abs_add_three (∑ v ∈ V, D v y)
      (∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y - refDensity Q y)
      (refDensity Q y - refDensity m (residueReduction hmQ y))
    have h3 := abs_of_nonpos (show ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y -
      refDensity Q y ≤ 0 by linarith)
    linarith
  have hE1 : residueAvg Q (fun y => ∑ v ∈ V, |D v y|) ≤ bmass V * mxProfile ι k := by
    rw [residueAvg_sum, bmass, sum_mul]
    refine sum_le_sum fun v hv => ?_
    have hdv : (Q - ones v) + ones v ≤ Q := by have := hdQ v hv; omega
    have eD : (fun y => |D v y|) = fun y => |bT Q (Q - ones v) v
        (refDensity k ∘ residueReduction (hkd v hv) - refDensity (Q - ones v)) y| := by
      funext y
      have h1 := congrFun (bT_comp_reduction (hkd v hv) hdv (refDensity k)) y
      have h2 := congrFun (bT_sub (Q := Q) (k := Q - ones v) v
        (refDensity k ∘ residueReduction (hkd v hv)) (refDensity (Q - ones v))) y
      simp only [hD]
      rw [h1, h2]
      rfl
    rw [eD, residueAvg_abs_bT hdv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [abs_sub_comm, Pi.sub_apply, Function.comp_apply] using
      residueAvg_abs_refDensity_sub_le_of_two_pow_le ι hk (hkd v hv)
  have hE2 : residueAvg Q (fun y => refDensity Q y -
      ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) = 1 - bmass V := by
    rw [residueAvg_sub, residueAvg_refDensity, residueAvg_sum_bT_refDensity V hdQ]
  have hE3 := residueAvg_abs_refDensity_sub_le_of_two_pow_le ι hm hmQ
  have hX := mul_le_mul_of_nonneg_right hb1 hMk
  calc _ ≤ residueAvg Q (fun y => ∑ v ∈ V, |D v y| + (refDensity Q y -
          ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) +
          |refDensity Q y - refDensity m (residueReduction hmQ y)|) := residueAvg_mono hpt
    _ = residueAvg Q (fun y => ∑ v ∈ V, |D v y|) + residueAvg Q (fun y => refDensity Q y -
          ∑ v ∈ V, bT Q (Q - ones v) v (refDensity (Q - ones v)) y) +
          residueAvg Q (fun y => |refDensity Q y - refDensity m (residueReduction hmQ y)|) := by
        rw [residueAvg_add, residueAvg_add]
    _ ≤ _ := by
        rw [hE2]
        linarith

end CollatzPosDens.Level.FixedTime
