module

public import Level.FixedTime.Propagation

/-!
# Fixed binary time: the terminal family and Lemma T (T1)

* `IsFP ℓ v` (first passage at a one-step): `v` ends in `1`, `Y(v) ≥ ℓ`, and `Y(p) < ℓ` for every
  proper prefix `p` of `v` ending in `1`. `FT ℓ N m`: first-passage words of length `≤ N` with
  overshoot `Y(v) - ℓ ≤ m`; it is prefix-free.
* The deficit, split as
  - `card_noFP_trailing_le` (a): no passage by `N` and `Y_N ≥ ℓ + m` forces the last `m+1` bits
    to be zero;
  - `card_noFP_low_le` (b): `Y_N < ℓ + m` is a binomial upper tail (`card_ones_gt_le`);
  - `bmass_FP_overshoot_le` (c): removing `m` zeros before the final `1` maps first-passage words
    with overshoot `> m` injectively to first-passage words, scaling mass by `2^{-m}`
    (finite form of the memoryless overshoot law);
  - `one_sub_bmass_FT_le`: `1 - mass FT ≤ 2^{-m-1} + exp(-2x²/N) + 2^{-m}`,
    `x = (μN - ℓ - m)/log₂ 3`.
* `ell`, `Ncap`, `FTJ`, `Zterm`, `Reachable`.
* `abs_Zterm_sub_Z_le` (T1): `|Z^term_{J,X}(t) - Z_J(t)| ≤ T_J` for `X` reachable at `J ≥ 1`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- The overshoot `Y(v) - ℓ`. -/
noncomputable def ovs (v : BWord) (ℓ : ℝ) : ℝ := Yv v - ℓ

/-- First passage at a one-step above level `ℓ`. -/
def IsFP (ℓ : ℝ) (v : BWord) : Prop :=
  v.getLast? = some true ∧ ℓ ≤ Yv v ∧
    ∀ i, 0 < i → i < v.length → v.getD (i - 1) false = true → Yv (v.take i) < ℓ

/-- Words of length `≤ N`. -/
def wordsUpTo (N : ℕ) : Finset BWord := (range (N + 1)).biUnion allWords

theorem mem_wordsUpTo {N : ℕ} {v : BWord} : v ∈ wordsUpTo N ↔ v.length ≤ N := by
  simp only [wordsUpTo, mem_biUnion, mem_range, mem_allWords]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro h
    exact ⟨v.length, by omega, rfl⟩

/-- The terminal family `FT(ℓ, N, m)`. -/
noncomputable def FT (ℓ : ℝ) (N m : ℕ) : Finset BWord := by
  classical exact (wordsUpTo N).filter (fun v => IsFP ℓ v ∧ ovs v ℓ ≤ m)

theorem mem_FT {ℓ : ℝ} {N m : ℕ} {v : BWord} :
    v ∈ FT ℓ N m ↔ v.length ≤ N ∧ IsFP ℓ v ∧ ovs v ℓ ≤ m := by
  simp only [FT, mem_filter, mem_wordsUpTo]

/-- A family of first-passage words is prefix-free. -/
theorem bPrefixFree_of_isFP {ℓ : ℝ} {V : Finset BWord} (hV : ∀ v ∈ V, IsFP ℓ v) :
    BPrefixFree V := by
  intro u hu v hv huv
  obtain ⟨hul, huY, -⟩ := hV u hu
  obtain ⟨-, -, hvFP⟩ := hV v hv
  by_contra hne
  obtain ⟨t, rfl⟩ := huv
  have ht : t ≠ [] := by
    rintro rfl
    exact hne (List.append_nil u).symm
  have hu0 : u ≠ [] := by
    rintro rfl
    simp at hul
  have hlen : 0 < u.length := List.length_pos_iff.2 hu0
  have htl : 0 < t.length := List.length_pos_iff.2 ht
  have e2 : (u ++ t).getD (u.length - 1) false = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getLast?_eq_getElem?, hul]
    rfl
  have h := hvFP u.length hlen (by rw [List.length_append]; omega) e2
  have e : (u ++ t).take u.length = u := by simp
  rw [e] at h
  linarith

theorem bPrefixFree_FT (ℓ : ℝ) (N m : ℕ) : BPrefixFree (FT ℓ N m) :=
  bPrefixFree_of_isFP fun _ hv => (mem_FT.1 hv).2.1

/-- Ones of a terminal word: `d(v) = (|v| - Y(v))/log₂ 3 ≤ (N - ℓ)/log₂ 3`. -/
theorem ones_le_of_mem_FT {ℓ : ℝ} {N m : ℕ} {v : BWord} (hv : v ∈ FT ℓ N m) :
    (ones v : ℝ) ≤ (N - ℓ) / L3 := by
  obtain ⟨hl, ⟨-, hY, -⟩, -⟩ := mem_FT.1 hv
  have hL3 : 0 < L3 := Real.logb_pos (by norm_num) (by norm_num)
  rw [le_div_iff₀ hL3]
  have : (v.length : ℝ) ≤ N := by exact_mod_cast hl
  unfold Yv at hY
  linarith

/-! ## The deficit -/

theorem Yv_append (a b : BWord) : Yv (a ++ b) = Yv a + Yv b := by
  simp only [Yv, List.length_append, ones_append]
  push_cast
  ring

@[simp] theorem Yv_nil : Yv [] = 0 := by simp [Yv]

theorem Yv_false : Yv [false] = 1 := by simp [Yv, ones]

theorem Yv_true : Yv [true] = 1 - L3 := by simp [Yv, ones]

theorem Yv_replicate_false (m : ℕ) : Yv (List.replicate m false) = m := by
  simp [Yv, ones, List.count_replicate]

theorem one_lt_L3 : 1 < L3 := by
  unfold L3
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_one]
  norm_num

theorem L3_lt_two : L3 < 2 := by
  unfold L3
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

theorem mu_pos : 0 < mu := by
  unfold mu
  linarith [L3_lt_two]

theorem mu_lt_one : mu < 1 := by
  unfold mu
  linarith [one_lt_L3]

theorem getD_append_left' {l l' : BWord} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i false = l.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_take' {l : BWord} {i j : ℕ} (h : j < i) :
    (l.take i).getD j false = l.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem getD_append_length (l : BWord) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getElem?_of_getD {l : BWord} {j : ℕ} (hj : j < l.length) (h : l.getD j false = true) :
    l[j]? = some true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
  rw [List.getElem?_eq_getElem hj]
  simpa using h

/-- If every prefix of `u` ending in `1` lies below `ℓ > 0`, then `Y(u) ≥ ℓ + c` forces the last
`c + 1` bits of `u` to be zero. -/
theorem trailing_zeros {ℓ : ℝ} (hℓ : 0 < ℓ) (u : BWord)
    (H : ∀ i, 0 < i → i ≤ u.length → u.getD (i - 1) false = true → Yv (u.take i) < ℓ)
    (c : ℕ) (hc : ℓ + c ≤ Yv u) :
    c + 1 ≤ u.length ∧ ∀ k, u.length - (c + 1) ≤ k → k < u.length → u.getD k false = false := by
  induction u using List.reverseRecOn generalizing c with
  | nil =>
    exfalso
    simp only [Yv_nil] at hc
    have : (0 : ℝ) ≤ c := by positivity
    linarith
  | append_singleton l b ih =>
    have Hl : ∀ i, 0 < i → i ≤ l.length → l.getD (i - 1) false = true →
        Yv (l.take i) < ℓ := by
      intro i hi hil hb
      have := H i hi (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [getD_append_left' (by omega)]; exact hb)
      rwa [List.take_append_of_le_length hil] at this
    cases b
    · rw [Yv_append, Yv_false] at hc
      rcases c with _ | c
      · refine ⟨by simp, fun k hk1 hk2 => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk1 hk2
        have : k = l.length := by omega
        subst this
        exact getD_append_length l false
      · obtain ⟨h1, h2⟩ := ih Hl c (by push_cast at hc; linarith)
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
          fun k hk1 hk2 => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk1 hk2
        rcases Nat.lt_or_ge k l.length with hk | hk
        · rw [getD_append_left' hk]
          exact h2 k (by omega) hk
        · have : k = l.length := by omega
          subst this
          exact getD_append_length l false
    · exfalso
      have := H (l.length + 1) (by omega) (by simp)
        (by simpa using getD_append_length l true)
      rw [List.take_of_length_le (by simp)] at this
      have : (0 : ℝ) ≤ c := by positivity
      linarith

/-- Without a first-passage prefix, every prefix ending in `1` lies below `ℓ`. -/
theorem Yv_take_lt_of_noFP {ℓ : ℝ} (u : BWord) (hu : ∀ v, v <+: u → ¬ IsFP ℓ v) :
    ∀ i, 0 < i → i ≤ u.length → u.getD (i - 1) false = true → Yv (u.take i) < ℓ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hiu hb
    by_contra hge
    push Not at hge
    apply hu (u.take i) (List.take_prefix _ _)
    refine ⟨?_, hge, fun i' hi' hi'l hb' => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine List.getLast?_eq_some_iff.2 ⟨u.take j, ?_⟩
      rw [List.take_add_one, getElem?_of_getD (by omega) (by simpa using hb)]
      rfl
    · rw [List.length_take, min_eq_left hiu] at hi'l
      rw [List.take_take, min_eq_left hi'l.le]
      rw [getD_take' (by omega)] at hb'
      exact ih i' hi'l hi' (by omega) hb'

open Classical in
/-- (a) No first passage by time `N` with `Y_N ≥ ℓ + m`: the last `m + 1` bits are zero. -/
theorem card_noFP_trailing_le {ℓ : ℝ} (hℓ : 0 < ℓ) {N m : ℕ} :
    (((allWords N).filter (fun u => (∀ v, v <+: u → ¬ IsFP ℓ v) ∧ ℓ + m ≤ Yv u)).card : ℝ) ≤
      2 ^ N * 2 ^ (-(m : ℤ) - 1) := by
  set S := (allWords N).filter (fun u => (∀ v, v <+: u → ¬ IsFP ℓ v) ∧ ℓ + m ≤ Yv u) with hS
  have hmem : ∀ u ∈ S, m + 1 ≤ N ∧
      u = u.take (N - (m + 1)) ++ List.replicate (m + 1) false := by
    intro u hu
    obtain ⟨hlen, hno, hY⟩ := mem_filter.1 hu
    rw [mem_allWords] at hlen
    obtain ⟨h1, h2⟩ := trailing_zeros hℓ u (Yv_take_lt_of_noFP u hno) m hY
    rw [hlen] at h1 h2
    refine ⟨h1, ?_⟩
    have hd : u.drop (N - (m + 1)) = List.replicate (m + 1) false := by
      refine List.eq_replicate_iff.2 ⟨by simp [hlen]; omega, fun b hb => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hb
      rw [List.getElem_drop]
      have hlt : N - (m + 1) + idx < u.length := by
        simp only [List.length_drop] at hidx
        omega
      have := h2 (N - (m + 1) + idx) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at this
      simpa using this
    conv_lhs => rw [← List.take_append_drop (N - (m + 1)) u]
    rw [hd]
  by_cases hN : m + 1 ≤ N
  · have hinj : Set.InjOn (fun u : BWord => u.take (N - (m + 1))) S := by
      intro u hu u' hu' h
      rw [(hmem u hu).2, (hmem u' hu').2]
      simp only at h
      rw [h]
    have hsub : S.image (fun u : BWord => u.take (N - (m + 1))) ⊆ allWords (N - (m + 1)) := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
      rw [mem_allWords, List.length_take, mem_allWords.1 (mem_filter.1 hu).1]
      omega
    have hc : S.card ≤ 2 ^ (N - (m + 1)) := by
      rw [← card_image_of_injOn hinj, ← card_allWords]
      exact card_le_card hsub
    have e : (2 : ℝ) ^ N * 2 ^ (-(m : ℤ) - 1) = 2 ^ (N - (m + 1)) := by
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        show N = (N - (m + 1)) + (m + 1) by omega, pow_add]
      simp only [show N - (m + 1) + (m + 1) - (m + 1) = N - (m + 1) by omega]
      field_simp
    rw [e]
    exact_mod_cast hc
  · have : S = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => hN (hmem u hu).1
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- (b) `Y_N < ℓ + m` is the binomial tail `d > N/2 + (μN - ℓ - m)/log₂ 3`. -/
theorem card_noFP_low_le {ℓ : ℝ} {N m : ℕ} (hN : 1 ≤ N) (hx : 0 ≤ mu * N - ℓ - m) :
    (((allWords N).filter (fun u => Yv u < ℓ + m)).card : ℝ) ≤
      2 ^ N * Real.exp (-2 * ((mu * N - ℓ - m) / L3) ^ 2 / N) := by
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  refine le_trans ?_ (card_ones_gt_le hN (div_nonneg hx hL3.le))
  have hsub : (allWords N).filter (fun u => Yv u < ℓ + m) ⊆
      (allWords N).filter (fun v => (N : ℝ) / 2 + (mu * N - ℓ - m) / L3 < ones v) := by
    intro u hu
    obtain ⟨hlen, hY⟩ := mem_filter.1 hu
    refine mem_filter.2 ⟨hlen, ?_⟩
    rw [mem_allWords] at hlen
    unfold Yv at hY
    rw [hlen] at hY
    have e : (N : ℝ) / 2 + (mu * N - ℓ - m) / L3 = (N - ℓ - m) / L3 := by
      unfold mu
      field_simp
      ring
    rw [e, div_lt_iff₀ hL3]
    linarith
  exact_mod_cast card_le_card hsub

theorem eq_take_append_replicate {u : BWord} {j : ℕ} (hj : j ≤ u.length)
    (h : ∀ k, j ≤ k → k < u.length → u.getD k false = false) :
    u = u.take j ++ List.replicate (u.length - j) false := by
  have hd : u.drop j = List.replicate (u.length - j) false := by
    refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [List.getElem_drop]
    have hlt : j + idx < u.length := by
      simp only [List.length_drop] at hidx
      omega
    have := h (j + idx) (by omega) hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at this
    simpa using this
  conv_lhs => rw [← List.take_append_drop j u]
  rw [hd]

open Classical in
/-- (c) First-passage words of length `≤ N` with overshoot `> m` have mass `≤ 2^{-m}`. -/
theorem bmass_FP_overshoot_le {ℓ : ℝ} (hℓ : 0 < ℓ) (N m : ℕ) :
    bmass ((wordsUpTo N).filter (fun v => IsFP ℓ v ∧ (m : ℝ) < ovs v ℓ)) ≤ 2 ^ (-(m : ℤ)) := by
  set Sc := (wordsUpTo N).filter (fun v => IsFP ℓ v ∧ (m : ℝ) < ovs v ℓ) with hSc
  set FPN := (wordsUpTo N).filter (fun w => IsFP ℓ w) with hFPN
  set f : BWord → BWord := fun v => v.take (v.length - 1 - m) ++ [true] with hf
  have key : ∀ v ∈ Sc, v = v.take (v.length - 1 - m) ++ (List.replicate m false ++ [true]) ∧
      (f v).length + m = v.length ∧ f v ∈ FPN := by
    intro v hv
    obtain ⟨hvN, ⟨hlast, hYv, hpre⟩, hov⟩ := mem_filter.1 hv
    rw [mem_wordsUpTo] at hvN
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 hlast
    have hlen : (u ++ [true]).length - 1 - m = u.length - m := by simp
    have H : ∀ i, 0 < i → i ≤ u.length → u.getD (i - 1) false = true → Yv (u.take i) < ℓ := by
      intro i hi hiu hb
      have := hpre i hi (by simp; omega) (by rw [getD_append_left' (by omega)]; exact hb)
      rwa [List.take_append_of_le_length hiu] at this
    have hYu : Yv (u ++ [true]) = Yv u + (1 - L3) := by rw [Yv_append, Yv_true]
    have hL := one_lt_L3
    unfold ovs at hov
    obtain ⟨h1, h2⟩ := trailing_zeros hℓ u H m (by linarith)
    set p := u.take (u.length - m) with hp
    have hu : u = p ++ List.replicate m false := by
      have := eq_take_append_replicate (j := u.length - m) (by omega)
        (fun k hk1 hk2 => h2 k (by omega) hk2)
      rwa [show u.length - (u.length - m) = m by omega] at this
    have hfv : f (u ++ [true]) = p ++ [true] := by
      simp only [hf, hlen]
      rw [List.take_append_of_le_length (by omega)]
    have hpl : p.length = u.length - m := by rw [hp, List.length_take]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hlen, List.take_append_of_le_length (by omega), ← List.append_assoc, ← hu]
    · rw [hfv]
      simp only [List.length_append, List.length_singleton, hpl]
      omega
    · rw [hfv]
      refine mem_filter.2 ⟨mem_wordsUpTo.2 ?_, List.getLast?_eq_some_iff.2 ⟨p, rfl⟩, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hvN ⊢
        omega
      · have hYp : Yv u = Yv p + m := by
          conv_lhs => rw [hu]
          rw [Yv_append, Yv_replicate_false]
        rw [Yv_append, Yv_true]
        linarith
      · intro i hi hil hb
        simp only [List.length_append, List.length_singleton] at hil
        rw [getD_append_left' (by omega), hp, getD_take' (by omega)] at hb
        rw [List.take_append_of_le_length (by omega), hp, List.take_take,
          min_eq_left (by omega)]
        exact H i hi (by omega) hb
  have hinj : Set.InjOn f Sc := by
    intro v hv v' hv' h
    have t1 : v.take (v.length - 1 - m) = v'.take (v'.length - 1 - m) := by
      have := congrArg List.dropLast h
      simpa [hf] using this
    rw [(key v hv).1, (key v' hv').1, t1]
  have hFP : BPrefixFree FPN := bPrefixFree_of_isFP (fun w hw => (mem_filter.1 hw).2)
  have himg : Sc.image f ⊆ FPN := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    exact (key v hv).2.2
  calc bmass Sc = ∑ v ∈ Sc, (2 : ℝ) ^ (-(m : ℤ)) * ((2 : ℝ) ^ (f v).length)⁻¹ := by
        unfold bmass
        refine sum_congr rfl fun v hv => ?_
        rw [← (key v hv).2.1, pow_add, zpow_neg, zpow_natCast, mul_inv]
        ring
    _ = 2 ^ (-(m : ℤ)) * bmass (Sc.image f) := by
        rw [← mul_sum, bmass, sum_image hinj]
    _ ≤ 2 ^ (-(m : ℤ)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans ?_ (bmass_le_one hFP)
        exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    _ = _ := mul_one _

open Classical in
/-- **The deficit** of the terminal family. -/
theorem one_sub_bmass_FT_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {N m : ℕ} (hN : 1 ≤ N)
    (hx : 0 ≤ mu * N - ℓ - m) :
    1 - bmass (FT ℓ N m) ≤ 2 ^ (-(m : ℤ) - 1) +
      Real.exp (-2 * ((mu * N - ℓ - m) / L3) ^ 2 / N) + 2 ^ (-(m : ℤ)) := by
  have hℓ0 : 0 < ℓ := by linarith
  set Sc := (wordsUpTo N).filter (fun v => IsFP ℓ v ∧ (m : ℝ) < ovs v ℓ) with hSc
  have hScP : BPrefixFree Sc := bPrefixFree_of_isFP fun v hv => (mem_filter.1 hv).2.1
  have hFTN : ∀ v ∈ FT ℓ N m, v.length ≤ N := fun v hv => (mem_FT.1 hv).1
  have hScN : ∀ v ∈ Sc, v.length ≤ N := fun v hv => mem_wordsUpTo.1 (mem_filter.1 hv).1
  set E := (allWords N).filter (fun u => ∃ v ∈ FT ℓ N m, v <+: u) with hE
  set Ec := (allWords N).filter (fun u => ∃ v ∈ Sc, v <+: u) with hEc
  set Sa := (allWords N).filter (fun u => (∀ v, v <+: u → ¬ IsFP ℓ v) ∧ ℓ + m ≤ Yv u) with hSa
  set Sb := (allWords N).filter (fun u => Yv u < ℓ + m) with hSb
  have hcov : allWords N ⊆ E ∪ Ec ∪ Sa ∪ Sb := by
    intro u hu
    have hlen := mem_allWords.1 hu
    by_cases hfp : ∃ v, v <+: u ∧ IsFP ℓ v
    · obtain ⟨v, hvu, hv⟩ := hfp
      have hvN : v.length ≤ N := hlen ▸ hvu.length_le
      by_cases hov : ovs v ℓ ≤ m
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.2 ⟨hu, v, mem_FT.2 ⟨hvN, hv, hov⟩, hvu⟩)))
      · push Not at hov
        exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨hu, v, mem_filter.2 ⟨mem_wordsUpTo.2 hvN, hv, hov⟩, hvu⟩)))
    · push Not at hfp
      by_cases hY : ℓ + m ≤ Yv u
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hu, hfp, hY⟩))
      · push Not at hY
        exact mem_union_right _ (mem_filter.2 ⟨hu, hY⟩)
  have hcard : (2 : ℝ) ^ N ≤ E.card + Ec.card + Sa.card + Sb.card := by
    have h := card_le_card hcov
    rw [card_allWords] at h
    have h2 : (E ∪ Ec ∪ Sa ∪ Sb).card ≤ E.card + Ec.card + Sa.card + Sb.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _)
    exact_mod_cast h.trans h2
  have hbE := bmass_eq_card_ext (bPrefixFree_FT ℓ N m) hFTN
  have hbEc := bmass_eq_card_ext hScP hScN
  have ha : (Sa.card : ℝ) ≤ 2 ^ N * 2 ^ (-(m : ℤ) - 1) := card_noFP_trailing_le hℓ0
  have hb : (Sb.card : ℝ) ≤ 2 ^ N * Real.exp (-2 * ((mu * N - ℓ - m) / L3) ^ 2 / N) :=
    card_noFP_low_le hN hx
  have hc := bmass_FP_overshoot_le hℓ0 N m
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have ha' : (Sa.card : ℝ) / 2 ^ N ≤ 2 ^ (-(m : ℤ) - 1) := by
    rw [div_le_iff₀ h2N]
    linarith
  have hb' : (Sb.card : ℝ) / 2 ^ N ≤ Real.exp (-2 * ((mu * N - ℓ - m) / L3) ^ 2 / N) := by
    rw [div_le_iff₀ h2N]
    linarith
  have hsum : (1 : ℝ) ≤ E.card / 2 ^ N + Ec.card / 2 ^ N + Sa.card / 2 ^ N + Sb.card / 2 ^ N := by
    rw [← add_div, ← add_div, ← add_div, le_div_iff₀ h2N, one_mul]
    exact hcard
  rw [hbE]
  rw [hbEc] at hc
  linarith

/-! ## The terminal sum -/

namespace Sched

variable {σ : Sched}

/-- `ℓ_d(X) = log₂(X 3^d / (t 2^{S_J}))`. -/
noncomputable def ell (σ : Sched) (J : ℕ) (X : ℝ) (t d : ℕ) : ℝ :=
  Real.logb 2 (X * 3 ^ d / (t * 2 ^ σ.S J))

/-- The length cap `N = ⌊ℓ/μ + ζ_J⌋`. -/
noncomputable def Ncap (σ : Sched) (J : ℕ) (ℓ : ℝ) : ℕ := ⌊ℓ / mu + σ.zeta J⌋₊

/-- The terminal family of class `d`. -/
noncomputable def FTJ (σ : Sched) (J : ℕ) (X : ℝ) (t d : ℕ) : Finset BWord :=
  FT (σ.ell J X t d) (σ.Ncap J (σ.ell J X t d)) (σ.mT J)

/-- `Z^term_{J,X}(t)`. -/
noncomputable def Zterm (σ : Sched) (J : ℕ) (X : ℝ) (t : ℕ) : ℝ :=
  ∑ w ∈ σ.fam J, if BValid (t : ℚ) w then
    (bwt w : ℝ) * ∑ v ∈ σ.FTJ J X t (ones w), bterm (σ.k J) (bsrc w t) v else 0

/-- `X` is reachable at `J`: `X > 0` and every class level lies in `[1, ℓmax_J]`. -/
def Reachable (σ : Sched) (J : ℕ) (X : ℝ) (t : ℕ) : Prop :=
  0 < X ∧ ∀ d, σ.dminF J ≤ d → d ≤ σ.dmaxF J → 1 ≤ σ.ell J X t d ∧ σ.ell J X t d ≤ σ.lmax J

/-- `ζ_J ≥ 1` (from `hoeff`: `μζ - μ - m ≥ 0`). -/
theorem zeta_ge_one (hσ : σ.Good) {J : ℕ} (hJ : 1 ≤ J) : 1 ≤ σ.zeta J := by
  have hh := hσ.hoeff J hJ
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hs := Real.sqrt_nonneg ((σ.mT J : ℝ) * Real.log 2 * (σ.lmax J / mu))
  have h0 : 0 ≤ mu * σ.zeta J - mu - σ.mT J := le_trans (mul_nonneg hL3.le hs) hh
  have hm0 : (0 : ℝ) ≤ σ.mT J := Nat.cast_nonneg _
  have hmu := mu_pos
  by_contra hlt
  push Not at hlt
  have : mu * σ.zeta J < mu * 1 := mul_lt_mul_of_pos_left hlt hmu
  linarith

/-- The deficit of a class family at a reachable level is at most `2.5 · 2^{-m_J}`
(`one_sub_bmass_FT_le` with `hoeff`, `zeta_le`). -/
theorem one_sub_bmass_FTJ_le (hσ : σ.Good) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) :
    1 - bmass (σ.FTJ J X t d) ≤ 5 / 2 * 2 ^ (-(σ.mT J : ℤ)) := by
  set ℓ := σ.ell J X t d with hℓ
  set m := σ.mT J with hm
  have hmu := mu_pos
  have hmu1 := mu_lt_one
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hlm := hσ.lmax_ge J hJ
  have hz := hσ.zeta_le J hJ
  have hh := hσ.hoeff J hJ
  have hz1 := zeta_ge_one hσ hJ
  set N := σ.Ncap J ℓ with hNdef
  have hx0 : 0 ≤ ℓ / mu + σ.zeta J := by positivity
  have hNhi : (N : ℝ) ≤ ℓ / mu + σ.zeta J := Nat.floor_le hx0
  have hNlo : ℓ / mu + σ.zeta J < N + 1 := Nat.lt_floor_add_one _
  have hℓmu : ℓ ≤ ℓ / mu := by
    rw [le_div_iff₀ hmu]
    nlinarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N + 1 := by linarith
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hmuN : mu * (ℓ / mu) = ℓ := by field_simp
  set s := √((m : ℝ) * Real.log 2 * (σ.lmax J / mu)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hxs : L3 * s ≤ mu * N - ℓ - m := by
    have : mu * (ℓ / mu + σ.zeta J - 1) ≤ mu * N := by
      apply mul_le_mul_of_nonneg_left _ hmu.le
      linarith
    nlinarith
  have hx : 0 ≤ mu * N - ℓ - m := le_trans (mul_nonneg hL3.le hs0) hxs
  have hxL : s ≤ (mu * N - ℓ - m) / L3 := by
    rw [le_div_iff₀ hL3]
    linarith
  have hsq : (m : ℝ) * Real.log 2 * (σ.lmax J / mu) ≤ ((mu * N - ℓ - m) / L3) ^ 2 := by
    have h1 : s ^ 2 = (m : ℝ) * Real.log 2 * (σ.lmax J / mu) :=
      Real.sq_sqrt (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    rw [← h1]
    exact pow_le_pow_left₀ hs0 hxL 2
  have hN2 : (N : ℝ) ≤ 2 * (σ.lmax J / mu) := by
    have : ℓ / mu ≤ σ.lmax J / mu := div_le_div_of_nonneg_right hℓ2 hmu.le
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hexp : Real.exp (-2 * ((mu * N - ℓ - m) / L3) ^ 2 / N) ≤ 2 ^ (-(m : ℤ)) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : (2 : ℝ) ^ (-(m : ℤ)) = Real.exp (-(m * Real.log 2)) := by
      rw [zpow_neg, zpow_natCast, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hNpos]
    have hm0 : (0 : ℝ) ≤ m * Real.log 2 := by positivity
    nlinarith
  have hD := one_sub_bmass_FT_le hℓ1 hN1 hx
  have e2 : (2 : ℝ) ^ (-(m : ℤ) - 1) = 2 ^ (-(m : ℤ)) / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  have hFTJ : σ.FTJ J X t d = FT ℓ N m := rfl
  rw [hFTJ]
  rw [e2] at hD
  linarith

/-- Terminal words of a reachable class have at most `dT_J` ones. -/
theorem ones_le_dT (hσ : σ.Good) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) {v : BWord}
    (hv : v ∈ σ.FTJ J X t d) : ones v ≤ σ.dT J := by
  have hmu := mu_pos
  have hmu1 := mu_lt_one
  have hL3 : 0 < L3 := lt_trans one_pos one_lt_L3
  have hz1 := zeta_ge_one hσ hJ
  have h := ones_le_of_mem_FT hv
  have hx0 : 0 ≤ σ.ell J X t d / mu + σ.zeta J := by
    have : 0 ≤ σ.ell J X t d := by linarith
    positivity
  have hN : (σ.Ncap J (σ.ell J X t d) : ℝ) ≤ σ.ell J X t d / mu + σ.zeta J := Nat.floor_le hx0
  have hm1 : 0 ≤ 1 / mu - 1 := by
    have : 1 ≤ 1 / mu := by rw [le_div_iff₀ hmu]; linarith
    linarith
  have hb : (σ.Ncap J (σ.ell J X t d) : ℝ) - σ.ell J X t d ≤
      σ.lmax J * (1 / mu - 1) + σ.zeta J := by
    have e : σ.ell J X t d / mu - σ.ell J X t d = σ.ell J X t d * (1 / mu - 1) := by
      field_simp
    have := mul_le_mul_of_nonneg_right hℓ2 hm1
    linarith
  have h2 := hσ.dT_ge J hJ
  have : (ones v : ℝ) ≤ σ.dT J := h.trans ((div_le_div_of_nonneg_right hb hL3.le).trans h2)
  exact_mod_cast this

/-- Per class: `⟨|D_d|⟩_Q ≤ 2 𝔐_b(k_J) + 2.5 · 2^{-m_J}` with `Q = k_J + dT_J`
(`lemma0` at `k = m = k_J`). -/
theorem residueAvg_abs_termDiff_le (hσ : σ.Good) {J : ℕ} (hJ : 1 ≤ J) {X : ℝ} {t d : ℕ}
    (hℓ1 : 1 ≤ σ.ell J X t d) (hℓ2 : σ.ell J X t d ≤ σ.lmax J) :
    residueAvg (σ.k J + σ.dT J) (fun y => |∑ v ∈ σ.FTJ J X t d,
        bT (σ.k J + σ.dT J) (σ.k J) v (refDensity (σ.k J)) y -
        refDensity (σ.k J) (residueReduction (Nat.le_add_right _ _) y)|) ≤
      2 * mxProfile .b (σ.k J) + 5 / 2 * 2 ^ (-(σ.mT J : ℤ)) := by
  have h := lemma0 .b (bPrefixFree_FT (σ.ell J X t d) (σ.Ncap J (σ.ell J X t d)) (σ.mT J) :
      BPrefixFree (σ.FTJ J X t d)) (hσ.gate J) (Q := σ.k J + σ.dT J)
    (fun v hv => by have := ones_le_dT hσ hJ hℓ1 hℓ2 hv; omega) (hσ.gate J)
    (Nat.le_add_right _ _)
  have h2 := one_sub_bmass_FTJ_le hσ hJ hℓ1 hℓ2
  have hFTJ : σ.FTJ J X t d = FT (σ.ell J X t d) (σ.Ncap J (σ.ell J X t d)) (σ.mT J) := rfl
  rw [hFTJ] at h2 ⊢
  linarith

/-- **Lemma T, (T1).** -/
theorem abs_Zterm_sub_Z_le (hσ : σ.Good) {t : ℕ} (ht : 2 ^ 10 ≤ t) {J : ℕ} (hJ : 1 ≤ J)
    {X : ℝ} (hX : σ.Reachable J X t) : |σ.Zterm J X t - σ.Z J t| ≤ σ.Tm J := by
  set Q := σ.k J + σ.dT J with hQ
  set k := σ.k J with hk
  have hkQ : k ≤ Q := Nat.le_add_right _ _
  set f : ℕ → ResidueGroup Q → ℝ := fun d y => ∑ v ∈ σ.FTJ J X t d, bT Q k v (refDensity k) y -
      refDensity k (residueReduction hkQ y) with hf
  have ht1 : 1 ≤ t := le_trans Nat.one_le_two_pow ht
  have hdiff : σ.Zterm J X t - σ.Z J t = ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * f (ones w) ((bsrc w t).num : ResidueGroup Q) else 0) := by
    unfold Zterm Z
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨-, h1, h2, -⟩ := mem_fam hσ hw
    obtain ⟨hl1, hl2⟩ := hX.2 (ones w) h1 h2
    by_cases hv : BValid (t : ℚ) w
    · simp only [if_pos hv]
      obtain ⟨s, hs⟩ := bvalid_iff_exists_int.1 hv
      have e1 : ∑ v ∈ σ.FTJ J X t (ones w), bterm k (bsrc w t) v =
          ∑ v ∈ σ.FTJ J X t (ones w), bT Q k v (refDensity k) (s : ResidueGroup Q) := by
        rw [hs]
        refine sum_congr rfl fun v hv' => ?_
        have h1 : k + ones v ≤ Q := by have := ones_le_dT hσ hJ hl1 hl2 hv'; omega
        rw [bT_intCast h1]
        rfl
      have e2 : bterm k (t : ℚ) w = (bwt w : ℝ) * refDensity k (s : ResidueGroup k) := by
        rw [bterm, if_pos hv, hs, Rat.num_intCast]
      rw [e1, e2, hs, Rat.num_intCast, hf]
      simp only [residueReduction_intCast]
      ring
    · simp only [if_neg hv, bterm, sub_zero]
  have hpk : ∀ d ∈ Icc (σ.dminF J) (σ.dmaxF J),
      ∑ w ∈ (σ.fam J).filter (fun w => ones w = d), (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) ≤
      (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * mxProfile .b k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ))) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.1 hd
    obtain ⟨hl1, hl2⟩ := hX.2 d hd1 hd2
    have hre : ∑ w ∈ (σ.fam J).filter (fun w => ones w = d), (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) =
        ∑ w ∈ (σ.fam J).filter (fun w => ones w = d), (if BValid (t : ℚ) w then
        (bwt w : ℝ) * |f d ((bsrc w t).num : ResidueGroup Q)| else 0) :=
      sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2]
    rw [hre]
    have hcls := class_sum_le (Q := Q) (S := σ.S J) (d := d) ht1
      (A' := 3 / 4 + 2 ^ (-100 : ℤ)) (by positivity) ((σ.fam J).filter (fun w => ones w = d))
      (fun w hw => by
        obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
        obtain ⟨h1, -, -, h4⟩ := mem_fam hσ hw1
        exact ⟨h1, hw2, h4⟩) (f d)
    have hT : residueAvg Q (fun y => |f d y|) ≤
        2 * mxProfile .b k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ)) :=
      residueAvg_abs_termDiff_le hσ hJ hl1 hl2
    have hnn : 0 ≤ residueAvg Q (fun y => |f d y|) := by
      unfold residueAvg
      exact mul_nonneg (by positivity) (sum_nonneg fun y _ => abs_nonneg _)
    have hp : (3 : ℝ) ^ (Q + d) * 2 ^ 40 ≤ 2 ^ σ.S J := by
      have h1 : (3 : ℕ) ^ (Q + d) ≤ 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hQ]; omega)
      exact_mod_cast (Nat.mul_le_mul_right _ h1).trans (hσ.tpack J hJ)
    have e : (2 : ℝ) ^ (-40 : ℤ) = 1 / 2 ^ 40 := by norm_num
    have hq : (3 : ℝ) ^ (Q + d) / 2 ^ σ.S J ≤ 2 ^ (-40 : ℤ) := by
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hA : (3 / 4 + 2 ^ (-100 : ℤ) + 2 ^ (-40 : ℤ) : ℝ) ≤ 3 / 4 + 2 ^ (-39 : ℤ) := by norm_num
    calc _ ≤ _ := hcls
      _ ≤ (3 / 4 + 2 ^ (-39 : ℤ)) * residueAvg Q (fun y => |f d y|) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
  have hbound : ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) ≤
      σ.W J * ((3 / 4 + 2 ^ (-39 : ℤ)) * (2 * mxProfile .b k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ)))) := by
    rw [← sum_fiberwise_of_maps_to (s := σ.fam J) (t := Icc (σ.dminF J) (σ.dmaxF J))
      (g := ones) (fun w hw => by
        obtain ⟨-, h1, h2, -⟩ := mem_fam hσ hw
        exact mem_Icc.2 ⟨h1, h2⟩)]
    refine (sum_le_sum hpk).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hMk : 0 ≤ mxProfile .b k := by
      refine mxProfile_nonneg .b ?_
      have : 1 ≤ k := le_trans (by rw [mxGateLevel_def]; exact Nat.one_le_two_pow) (hσ.gate J)
      exact_mod_cast this
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (Icc (σ.dminF J) (σ.dmaxF J)).card ≤ σ.W J := by
      rw [Nat.card_Icc]
      unfold W
      omega
    exact_mod_cast this
  have habs : |∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * f (ones w) ((bsrc w t).num : ResidueGroup Q) else 0)| ≤
      ∑ w ∈ σ.fam J, (if BValid (t : ℚ) w then
      (bwt w : ℝ) * |f (ones w) ((bsrc w t).num : ResidueGroup Q)| else 0) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_pos (by exact_mod_cast bwt_pos w)]
    · simp
  have hW : (σ.W J : ℝ) * 2 ^ (-(σ.mT J : ℤ)) ≤ 2 ^ (-100 : ℤ) := by
    have h := hσ.mT_ge J hJ
    rw [zpow_neg, zpow_natCast, zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : ((2 : ℝ) ^ (100 : ℤ))⁻¹ * 2 ^ σ.mT J = 2 ^ σ.mT J / 2 ^ 100 := by
      rw [zpow_ofNat]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    exact h
  have hc : (5 / 2 : ℝ) * 2 ^ (-100 : ℤ) ≤ 2 ^ (-98 : ℤ) := by norm_num
  rw [hdiff]
  refine habs.trans (hbound.trans ?_)
  unfold Tm
  have hW0 : (0 : ℝ) ≤ σ.W J := by positivity
  have hpos : (0 : ℝ) < 3 / 4 + 2 ^ (-39 : ℤ) := by positivity
  have key : (σ.W J : ℝ) * (2 * mxProfile .b k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ))) ≤
      2 * σ.W J * mxProfile .b k + 2 ^ (-98 : ℤ) := by
    have e : (σ.W J : ℝ) * (2 * mxProfile .b k + 5 / 2 * 2 ^ (-(σ.mT J : ℤ))) =
        2 * σ.W J * mxProfile .b k + 5 / 2 * ((σ.W J : ℝ) * 2 ^ (-(σ.mT J : ℤ))) := by ring
    rw [e]
    have h5 := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 5 / 2)
    exact (add_le_add_iff_left _).2 (h5.trans hc)
  calc (σ.W J : ℝ) * ((3 / 4 + 2 ^ (-39 : ℤ)) * (2 * mxProfile .b k + 5 / 2 *
        2 ^ (-(σ.mT J : ℤ))))
      = (3 / 4 + 2 ^ (-39 : ℤ)) * ((σ.W J : ℝ) * (2 * mxProfile .b k + 5 / 2 *
          2 ^ (-(σ.mT J : ℤ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hpos.le

end Sched

end CollatzPosDens.Level.FixedTime
