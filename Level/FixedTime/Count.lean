module

public import Level.FixedTime.Transfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Fixed binary time: counting lemmas

* `card_filter_cast_eq_le`, `sum_abs_le_histogram`: integers of a real interval of length `Λ`
  meet each class mod `3^Q` at most `Λ/3^Q + 1` times, so
  `∑_{s ∈ S} |f [s]_Q| ≤ (Λ/3^Q + 1) ∑_y |f y|`.
* `class_sum_le`: the histogram for one weight class of a fixed-length family:
  valid words with `d` ones and offsets in `[0, A]` have distinct sources in an interval of length
  `A 2^S / 3^d`, so `∑ wt(w) |f [s_w]| ≤ (A + 3^{Q+d}/2^S) ⟨|f|⟩_Q`.
* `card_ones_gt_le` (one-sided Hoeffding for fair bits) and `one_sub_bmass_window_le` (two-sided,
  for the block families: `1 - mass ≤ 2 exp(-2 r² / B)`).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- At most `Λ/3^Q + 1` integers of `[a, a + Λ]` lie in one class mod `3^Q`. -/
theorem card_filter_cast_eq_le {Q : ℕ} (S : Finset ℤ) {a Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hS : ∀ s ∈ S, a ≤ s ∧ (s : ℝ) ≤ a + Λ) (y : ResidueGroup Q) :
    ((Finset.filter (fun s : ℤ => ((s : ResidueGroup Q)) = y) S).card : ℝ) ≤
      Λ / 3 ^ Q + 1 := by
  set T := Finset.filter (fun s : ℤ => ((s : ResidueGroup Q)) = y) S with hT
  have hM : (0 : ℝ) < 3 ^ Q := by positivity
  rcases T.eq_empty_or_nonempty with h | ⟨s₀, hs₀⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have hmem : ∀ s ∈ T, s ∈ S ∧ (3 : ℤ) ^ Q ∣ s - s₀ := by
    intro s hs
    rw [hT, mem_filter] at hs hs₀
    refine ⟨hs.1, ?_⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub s₀ s (3 ^ Q)).1 (hs₀.2.trans hs.2.symm)
    exact_mod_cast h
  set lo : ℤ := ⌈(a - s₀) / 3 ^ Q⌉ with hlo_def
  set hi : ℤ := ⌊(a + Λ - s₀) / 3 ^ Q⌋ with hhi_def
  have hle : T.card ≤ (Icc lo hi).card := by
    refine card_le_card_of_injOn (fun s => (s - s₀) / 3 ^ Q) ?_ ?_
    · intro s hs
      obtain ⟨hsS, hd⟩ := hmem s hs
      have he : ((((s - s₀) / 3 ^ Q : ℤ)) : ℝ) = (s - s₀) / 3 ^ Q := by
        rw [eq_div_iff hM.ne']
        have := Int.ediv_mul_cancel hd
        exact_mod_cast this
      obtain ⟨h1, h2⟩ := hS s hsS
      simp only [coe_Icc, Set.mem_Icc]
      constructor
      · rw [hlo_def, Int.ceil_le, he]
        exact (div_le_div_iff_of_pos_right hM).2 (by linarith)
      · rw [hhi_def, Int.le_floor, he]
        exact (div_le_div_iff_of_pos_right hM).2 (by linarith)
    · intro s hs s' hs' h
      have h' : (s - s₀) / 3 ^ Q = (s' - s₀) / 3 ^ Q := h
      obtain ⟨-, hd⟩ := hmem s hs
      obtain ⟨-, hd'⟩ := hmem s' hs'
      have e1 := Int.ediv_mul_cancel hd
      have e2 := Int.ediv_mul_cancel hd'
      rw [h'] at e1
      linarith
  calc (T.card : ℝ) ≤ (Icc lo hi).card := by exact_mod_cast hle
    _ ≤ Λ / 3 ^ Q + 1 := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max]
      have hlo : (a - s₀) / 3 ^ Q ≤ lo := Int.le_ceil _
      have hhi : (hi : ℝ) ≤ (a + Λ - s₀) / 3 ^ Q := Int.floor_le _
      have hdiff : (a + Λ - s₀) / 3 ^ Q - (a - s₀) / 3 ^ Q = Λ / 3 ^ Q := by ring
      push_cast
      apply max_le
      · linarith
      · positivity

/-- **Histogram over an interval.** -/
theorem sum_abs_le_histogram {Q : ℕ} (S : Finset ℤ) {a Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hS : ∀ s ∈ S, a ≤ s ∧ (s : ℝ) ≤ a + Λ) (f : ResidueGroup Q → ℝ) :
    ∑ s ∈ S, |f (s : ResidueGroup Q)| ≤ (Λ / 3 ^ Q + 1) * ∑ y, |f y| := by
  rw [← sum_fiberwise S (fun s : ℤ => (s : ResidueGroup Q)) (fun s => |f (s : ResidueGroup Q)|),
    mul_sum]
  refine sum_le_sum fun y _ => ?_
  have e : ∑ s ∈ Finset.filter (fun s : ℤ => ((s : ResidueGroup Q)) = y) S,
      |f (s : ResidueGroup Q)| =
      ((Finset.filter (fun s : ℤ => ((s : ResidueGroup Q)) = y) S).card : ℝ) * |f y| := by
    rw [sum_congr rfl (fun s hs => by rw [(mem_filter.1 hs).2]), sum_const, nsmul_eq_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (card_filter_cast_eq_le S hΛ hS y) (abs_nonneg _)

/-- **Histogram for one weight class**. Let `t ≥ 1` be an integer and `A`
a finite family of words, all of length `S`, all with `d` ones and offset in `[0, A']`. Then
`∑_{w ∈ A valid at t} wt(w) |f [s_w]_Q| ≤ (A' + 3^{Q+d} / 2^S) ⟨|f|⟩_Q`. -/
theorem class_sum_le {Q S d t : ℕ} (ht : 1 ≤ t) {A' : ℝ} (hA' : 0 ≤ A') (A : Finset BWord)
    (hA : ∀ w ∈ A, w.length = S ∧ ones w = d ∧ (boff w : ℝ) ≤ A') (f : ResidueGroup Q → ℝ) :
    ∑ w ∈ A, (if BValid (t : ℚ) w then (bwt w : ℝ) * |f ((bsrc w t).num : ResidueGroup Q)|
      else 0) ≤ (A' + 3 ^ (Q + d) / 2 ^ S) * residueAvg Q (fun y => |f y|) := by
  set c : ℝ := 3 ^ d / 2 ^ S with hc
  have hc0 : 0 < c := by positivity
  set Af := A.filter (fun w => BValid (t : ℚ) w) with hAf
  have hnum : ∀ w ∈ Af, bsrc w t = ((bsrc w t).num : ℚ) := fun w hw =>
    ((Rat.den_eq_one_iff _).1 (mem_filter.1 hw).2).symm
  have hbwt : ∀ w ∈ A, (bwt w : ℝ) = c := by
    intro w hw
    obtain ⟨h1, h2, -⟩ := hA w hw
    simp [bwt, h1, h2, hc]
  have hreal : ∀ w ∈ Af, (t : ℝ) = c * ((bsrc w t).num : ℝ) + (boff w : ℝ) := by
    intro w hw
    have h := affine_identity w t
    rw [hnum w hw] at h
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at h'
    rw [hbwt w (mem_filter.1 hw).1] at h'
    exact h'
  have e1 : ∑ w ∈ A, (if BValid (t : ℚ) w then (bwt w : ℝ) * |f ((bsrc w t).num : ResidueGroup Q)|
      else 0) = c * ∑ w ∈ Af, |f ((bsrc w t).num : ResidueGroup Q)| := by
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [hbwt w (mem_filter.1 hw).1]
  have hnat : ∀ w ∈ Af, bsrc w t = (((bsrc w t).num.toNat : ℕ) : ℚ) := by
    intro w hw
    have hpos := bsrc_pos_of_valid (n := (t : ℤ)) (v := w) (by omega)
      (by simpa using (mem_filter.1 hw).2)
    push_cast at hpos
    have h0 : 0 ≤ (bsrc w t).num := (Rat.num_pos.2 hpos).le
    rw [hnum w hw]
    exact_mod_cast (Int.toNat_of_nonneg h0).symm
  have hinj : Set.InjOn (fun w => (bsrc w t).num) Af := by
    intro w hw w' hw' h
    have h' : (bsrc w t).num = (bsrc w' t).num := h
    have hu := hnat w hw
    have hv := hnat w' hw'
    rw [h'] at hu
    exact eq_of_bsrc_eq ht (by rw [(hA w (mem_filter.1 hw).1).1, (hA w' (mem_filter.1 hw').1).1])
      hu hv
  rw [e1, ← sum_image (f := fun s : ℤ => |f (s : ResidueGroup Q)|) hinj]
  have hΛ : 0 ≤ A' / c := by positivity
  have hS' : ∀ s ∈ Af.image (fun w => (bsrc w t).num), ((t : ℝ) - A') / c ≤ s ∧
      (s : ℝ) ≤ ((t : ℝ) - A') / c + A' / c := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hs
    have hr := hreal w hw
    have hb0 : (0 : ℝ) ≤ boff w := by exact_mod_cast boff_nonneg w
    have hbA := (hA w (mem_filter.1 hw).1).2.2
    have hs_eq : (((bsrc w t).num : ℤ) : ℝ) = ((t : ℝ) - boff w) / c := by
      rw [eq_div_iff hc0.ne']
      linarith
    rw [hs_eq, ← add_div]
    constructor
    · exact (div_le_div_iff_of_pos_right hc0).2 (by linarith)
    · exact (div_le_div_iff_of_pos_right hc0).2 (by linarith)
  calc c * ∑ s ∈ Af.image (fun w => (bsrc w t).num), |f (s : ResidueGroup Q)|
      ≤ c * ((A' / c / 3 ^ Q + 1) * ∑ y, |f y|) :=
        mul_le_mul_of_nonneg_left (sum_abs_le_histogram _ hΛ hS' f) hc0.le
    _ = (A' + 3 ^ (Q + d) / 2 ^ S) * residueAvg Q (fun y => |f y|) := by
        rw [residueAvg, zpow_neg, zpow_natCast, hc, pow_add]
        field_simp

/-- The moment generating sum `∑_{|v| = N} exp(λ(d(v) - N/2)) = (e^{λ/2} + e^{-λ/2})^N`. -/
theorem sum_exp_ones (N : ℕ) (l : ℝ) :
    ∑ v ∈ allWords N, Real.exp (l * ((ones v : ℝ) - N / 2)) =
      (Real.exp (l / 2) + Real.exp (-(l / 2))) ^ N := by
  induction N with
  | zero => simp [allWords]
  | succ n ih =>
    have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
      intro p q h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [allWords, sum_image (fun p _ q _ h => hinj h), sum_product, Fintype.sum_bool, pow_succ,
      ← ih, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have h1 : ((ones (true :: w) : ℕ) : ℝ) = ones w + 1 := by simp [ones]
    have h0 : ((ones (false :: w) : ℕ) : ℝ) = ones w := by simp [ones]
    rw [h1, h0, mul_add, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1 <;> congr 1 <;> ring

/-- Flipping every bit: `d(v̄) + d(v) = |v|`. -/
theorem ones_map_not (v : BWord) : ones (v.map not) + ones v = v.length := by
  induction v with
  | nil => simp
  | cons b v ih =>
    cases b <;> simp [ones] at ih ⊢ <;> omega

/-- **One-sided Hoeffding** for `N` fair bits: `#{v ∈ {0,1}^N : d(v) > N/2 + x} ≤
2^N exp(-2x²/N)` for `x ≥ 0`. -/
theorem card_ones_gt_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    (((allWords N).filter (fun v => (N : ℝ) / 2 + x < ones v)).card : ℝ) ≤
      2 ^ N * Real.exp (-2 * x ^ 2 / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set l : ℝ := 4 * x / N with hl
  have hl0 : 0 ≤ l := by positivity
  have hmark : (((allWords N).filter (fun v => (N : ℝ) / 2 + x < ones v)).card : ℝ) *
      Real.exp (l * x) ≤ ∑ v ∈ allWords N, Real.exp (l * ((ones v : ℝ) - N / 2)) := by
    calc _ = ∑ v ∈ (allWords N).filter (fun v => (N : ℝ) / 2 + x < ones v), Real.exp (l * x) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ (allWords N).filter (fun v => (N : ℝ) / 2 + x < ones v),
            Real.exp (l * ((ones v : ℝ) - N / 2)) := by
          refine sum_le_sum fun v hv => ?_
          rw [mem_filter] at hv
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hv.2]) hl0)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have hM : ∑ v ∈ allWords N, Real.exp (l * ((ones v : ℝ) - N / 2)) ≤
      2 ^ N * Real.exp (N * l ^ 2 / 8) := by
    rw [sum_exp_ones]
    have hc : Real.exp (l / 2) + Real.exp (-(l / 2)) ≤ 2 * Real.exp (l ^ 2 / 8) := by
      have h := Real.cosh_le_exp_half_sq (l / 2)
      rw [Real.cosh_eq] at h
      have e : (l / 2) ^ 2 / 2 = l ^ 2 / 8 := by ring
      rw [e] at h
      linarith
    calc (Real.exp (l / 2) + Real.exp (-(l / 2))) ^ N ≤ (2 * Real.exp (l ^ 2 / 8)) ^ N :=
          pow_le_pow_left₀ (by positivity) hc N
      _ = 2 ^ N * Real.exp (N * l ^ 2 / 8) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
  have h1 : (((allWords N).filter (fun v => (N : ℝ) / 2 + x < ones v)).card : ℝ) ≤
      2 ^ N * Real.exp (N * l ^ 2 / 8) / Real.exp (l * x) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith
  have he : (N : ℝ) * l ^ 2 / 8 - l * x = -2 * x ^ 2 / N := by
    rw [hl]
    field_simp
    ring
  rwa [mul_div_assoc, ← Real.exp_sub, he] at h1

/-- **Two-sided Hoeffding for a block window.** For `2r ≤ B`, `1 ≤ B`, the words of length `B`
with `⌈B/2⌉ - r ≤ d ≤ ⌊B/2⌋ + r` (written `(B + 1 - 2r)/2 ≤ d ≤ (B + 2r)/2`) have mass at least
`1 - 2 exp(-2 r² / B)`. -/
theorem one_sub_bmass_window_le {B r : ℕ} (hB : 1 ≤ B) (hr : 2 * r ≤ B) :
    1 - bmass ((allWords B).filter (fun v => (B + 1 - 2 * r) / 2 ≤ ones v ∧
      ones v ≤ (B + 2 * r) / 2)) ≤ 2 * Real.exp (-2 * (r : ℝ) ^ 2 / B) := by
  set F := (allWords B).filter (fun v => (B + 1 - 2 * r) / 2 ≤ ones v ∧
      ones v ≤ (B + 2 * r) / 2) with hF
  set G := (allWords B).filter (fun v => ¬ ((B + 1 - 2 * r) / 2 ≤ ones v ∧
      ones v ≤ (B + 2 * r) / 2)) with hG
  set U := (allWords B).filter (fun v => (B : ℝ) / 2 + r < ones v) with hU
  set L := (allWords B).filter (fun v => 2 * ones v + 2 * r < B) with hL
  have h2B : (0 : ℝ) < 2 ^ B := by positivity
  have hmass : bmass F = F.card / 2 ^ B := by
    rw [bmass, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_allWords.1 (mem_filter.1 hv).1]
  have hcard : (F.card : ℝ) + G.card = 2 ^ B := by
    have := card_filter_add_card_filter_not (s := allWords B)
      (fun v => (B + 1 - 2 * r) / 2 ≤ ones v ∧ ones v ≤ (B + 2 * r) / 2)
    rw [card_allWords] at this
    exact_mod_cast this
  have hcastU : ∀ v : BWord, B + 2 * r < 2 * ones v → (B : ℝ) / 2 + r < ones v := by
    intro v h
    have : (B : ℝ) + 2 * r < 2 * ones v := by exact_mod_cast h
    linarith
  have hsub : G ⊆ U ∪ L := by
    intro v hv
    rw [hG, mem_filter] at hv
    rw [mem_union, hU, hL, mem_filter, mem_filter]
    by_cases h : (B + 1 - 2 * r) / 2 ≤ ones v
    · left
      exact ⟨hv.1, hcastU v (by omega)⟩
    · right
      exact ⟨hv.1, by omega⟩
  have hLU : L.card ≤ U.card := by
    refine card_le_card_of_injOn (fun v => v.map not) ?_ ?_
    · intro v hv
      rw [hL, coe_filter] at hv
      obtain ⟨hv1, hv2⟩ := hv
      have hlen := mem_allWords.1 hv1
      have h := ones_map_not v
      rw [hU, coe_filter]
      dsimp only
      refine ⟨mem_allWords.2 (by simp [hlen]), hcastU _ (by omega)⟩
    · intro a _ b _ h
      have h' : a.map not = b.map not := h
      have := congrArg (List.map not) h'
      simpa [List.map_map, Function.comp_def] using this
  have hUb := card_ones_gt_le hB (x := r) (Nat.cast_nonneg r)
  have hGU : (G.card : ℝ) ≤ 2 * (2 ^ B * Real.exp (-2 * (r : ℝ) ^ 2 / B)) := by
    have h1 : G.card ≤ U.card + L.card := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (G.card : ℝ) ≤ U.card + L.card := by exact_mod_cast h1
    have h3 : (L.card : ℝ) ≤ U.card := by exact_mod_cast hLU
    linarith
  rw [hmass, show 1 - (F.card : ℝ) / 2 ^ B = G.card / 2 ^ B by field_simp; linarith,
    div_le_iff₀ h2B]
  linarith

end CollatzPosDens.Level.FixedTime
