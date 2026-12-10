module

public import Level.FormA.Path
public import Mathlib.Data.ZMod.Basic

/-!
# Counting valid tuples (C1–C6)

* `card_filter_piFinset_last`: split the last coordinate off a filtered box.
* `card_filter_Ico_periodic` (C1): a `6`-periodic predicate on `Ico a (a + 6m)`.
* `count_good` (C2): for `¬ 3 ∣ y`, exactly `L/3` of the `Z` in a window of length `L`
  (`6 ∣ L`, below `E`) have `3 ∣ 2^(E-Z) y - 1` and `¬ 9 ∣ 2^(E-Z) y - 1`.
* `count_base` (C3): exactly `L/6` of them have `9 ∣ 2^E y - (2^Z + 3)`.
* `count_valid` (C4): `#{z ∈ windows | 3^(k+2) ∣ 2^E y - sumS (k+1) z} ≥ (L/3)^k (L/6)`.
* `card_valid_ge` (C6): `#{x ∈ windows of length k+2 | 3^(k+2) ∣ numer x} ≥ L (L/3)^k (L/6)`.

The class facts mod `9` are checked by `decide` on `ZMod 9`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.DesignP

/-- Split the last coordinate off a filtered box. -/
theorem card_filter_piFinset_last {n : ℕ} (S : Fin (n + 1) → Finset ℕ)
    (P : (Fin (n + 1) → ℕ) → Prop) [DecidablePred P] :
    #{r ∈ Fintype.piFinset S | P r} =
      ∑ Z ∈ S (Fin.last n),
        #{r ∈ Fintype.piFinset (Fin.init S) | P (Fin.snoc r Z : Fin (n + 1) → ℕ)} := by
  rw [card_eq_sum_card_fiberwise (f := fun r => r (Fin.last n)) (t := S (Fin.last n))]
  · refine sum_congr rfl fun Z _ => ?_
    rw [filter_filter]
    refine card_nbij' Fin.init (fun r => (Fin.snoc r Z : Fin (n + 1) → ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq] at hr ⊢
      obtain ⟨hr1, hr2, hr3⟩ := hr
      refine ⟨(Fin.mem_piFinset_iff_last_init.1 hr1).2, ?_⟩
      rw [← hr3, Fin.snoc_init_self]
      exact hr2
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq] at hr ⊢
      obtain ⟨hr1, hr2⟩ := hr
      refine ⟨?_, hr2, Fin.snoc_last _ _⟩
      rw [Fin.mem_piFinset_iff_last_init, Fin.snoc_last, Fin.init_snoc]
      exact ⟨by assumption, hr1⟩
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq] at hr
      rw [← hr.2.2]
      exact Fin.snoc_init_self r
    · intro r _
      exact Fin.init_snoc _ _
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq] at hr
    exact (Fin.mem_piFinset_iff_last_init.1 hr.1).1

/-- One block of a `6`-periodic predicate. -/
theorem card_filter_Ico_block (f : ℕ → Prop) [DecidablePred f] (hf : ∀ x, f (x + 6) ↔ f x) :
    ∀ a, #{x ∈ Ico a (a + 6) | f x} = #{x ∈ range 6 | f x}
  | 0 => by rw [zero_add, range_eq_Ico]
  | a + 1 => by
      rw [← card_filter_Ico_block f hf a]
      simp only [card_filter]
      have h1 : (∑ x ∈ Ico a (a + 7), if f x then 1 else 0) =
          (if f a then 1 else 0) + ∑ x ∈ Ico (a + 1) (a + 7), if f x then 1 else 0 :=
        sum_eq_sum_Ico_succ_bot (by omega) _
      have h2 : (∑ x ∈ Ico a (a + 7), if f x then 1 else 0) =
          (∑ x ∈ Ico a (a + 6), if f x then 1 else 0) + if f (a + 6) then 1 else 0 :=
        sum_Ico_succ_top (by omega) _
      have h3 : (if f (a + 6) then 1 else 0) = (if f a then 1 else 0) := by
        simp only [hf a]
      change (∑ x ∈ Ico (a + 1) (a + 7), if f x then 1 else 0) = _
      omega

/-- **C1.** A `6`-periodic predicate on `Ico a (a + 6m)`. -/
theorem card_filter_Ico_periodic (f : ℕ → Prop) [DecidablePred f] (hf : ∀ x, f (x + 6) ↔ f x)
    (a : ℕ) : ∀ m, #{x ∈ Ico a (a + 6 * m) | f x} = m * #{x ∈ range 6 | f x}
  | 0 => by simp
  | m + 1 => by
      have hm := card_filter_Ico_periodic f hf a m
      have hb := card_filter_Ico_block f hf (a + 6 * m)
      simp only [card_filter] at hm hb ⊢
      rw [show a + 6 * (m + 1) = a + 6 * m + 6 by ring,
        ← sum_Ico_consecutive _ (by omega : a ≤ a + 6 * m) (by omega : a + 6 * m ≤ a + 6 * m + 6),
        hm, hb]
      ring

/-! ### Residues mod 9 -/

theorem dvd3_iff_zmod9 (w : ℤ) : (3 : ℤ) ∣ w ↔ 3 * (w : ZMod 9) = 0 := by
  rw [show (3 : ZMod 9) * (w : ZMod 9) = ((3 * w : ℤ) : ZMod 9) by push_cast; ring,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [show ((9 : ℕ) : ℤ) = 3 * 3 by norm_num, mul_dvd_mul_iff_left (by norm_num)]

theorem dvd9_iff_zmod9 (w : ℤ) : (9 : ℤ) ∣ w ↔ (w : ZMod 9) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem two_pow_sub_zmod9 {E Z : ℕ} (h : Z ≤ E) : (2 : ZMod 9) ^ (E - Z) = 2 ^ E * 5 ^ Z := by
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, ← mul_pow]
  rw [show (2 : ZMod 9) * 5 = 1 by decide, one_pow, mul_one]

theorem zmod9_count_two : ∀ u : ZMod 9, 3 * u ≠ 0 →
    #{x ∈ range 6 | 3 * (u * 5 ^ x - 1) = 0 ∧ u * 5 ^ x - 1 ≠ 0} = 2 := by
  decide

theorem zmod9_count_one : ∀ u : ZMod 9, 3 * u ≠ 0 → #{x ∈ range 6 | u - 2 ^ x - 3 = 0} = 1 := by
  decide

theorem unit_zmod9 {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (E : ℕ) : 3 * ((2 : ZMod 9) ^ E * y) ≠ 0 := by
  intro h
  have h' : (3 : ℤ) ∣ 2 ^ E * y := (dvd3_iff_zmod9 _).2 (by push_cast; exact h)
  exact hy ((Int.prime_three.dvd_or_dvd h').resolve_left (three_not_dvd_two_pow E))

/-- **C2.** Two classes in six. -/
theorem count_good {L : ℕ} (hL : 6 ∣ L) {a b E : ℕ} (hb : b = a + L) (hbE : b ≤ E) {y : ℤ}
    (hy : ¬ (3 : ℤ) ∣ y) :
    #{Z ∈ Ico a b | (3 : ℤ) ∣ 2 ^ (E - Z) * y - 1 ∧ ¬ (9 : ℤ) ∣ 2 ^ (E - Z) * y - 1} = L / 3 := by
  obtain ⟨m, rfl⟩ := hL
  subst hb
  set u : ZMod 9 := 2 ^ E * (y : ZMod 9) with hu_def
  have hcongr : ∀ Z ∈ Ico a (a + 6 * m),
      ((3 : ℤ) ∣ 2 ^ (E - Z) * y - 1 ∧ ¬ (9 : ℤ) ∣ 2 ^ (E - Z) * y - 1) ↔
        (3 * (u * 5 ^ Z - 1) = 0 ∧ u * 5 ^ Z - 1 ≠ 0) := by
    intro Z hZ
    have hZE : Z ≤ E := by
      rw [mem_Ico] at hZ
      omega
    have hcast : (((2 : ℤ) ^ (E - Z) * y - 1 : ℤ) : ZMod 9) = u * 5 ^ Z - 1 := by
      push_cast
      rw [two_pow_sub_zmod9 hZE, hu_def]
      ring
    rw [dvd3_iff_zmod9, dvd9_iff_zmod9, hcast]
  rw [filter_congr hcongr]
  rw [card_filter_Ico_periodic _ (fun x => by rw [pow_add, show (5 : ZMod 9) ^ 6 = 1 by decide,
    mul_one]) a m, zmod9_count_two u (unit_zmod9 hy E)]
  omega

/-- **C3.** One class in six. -/
theorem count_base {L : ℕ} (hL : 6 ∣ L) {a b : ℕ} (hb : b = a + L) (E : ℕ) {y : ℤ}
    (hy : ¬ (3 : ℤ) ∣ y) :
    #{Z ∈ Ico a b | (9 : ℤ) ∣ 2 ^ E * y - (2 ^ Z + 3)} = L / 6 := by
  obtain ⟨m, rfl⟩ := hL
  subst hb
  set u : ZMod 9 := 2 ^ E * (y : ZMod 9) with hu_def
  have hcongr : ∀ Z ∈ Ico a (a + 6 * m),
      (9 : ℤ) ∣ 2 ^ E * y - (2 ^ Z + 3) ↔ u - 2 ^ Z - 3 = 0 := by
    intro Z _
    rw [dvd9_iff_zmod9, hu_def]
    push_cast
    ring_nf
  rw [filter_congr hcongr]
  rw [card_filter_Ico_periodic _ (fun x => by rw [pow_add, show (2 : ZMod 9) ^ 6 = 1 by decide,
    mul_one]) a m, zmod9_count_one u (unit_zmod9 hy E)]
  omega

/-- **C4.** Lower bound for the number of valid lower parts. -/
theorem count_valid {L : ℕ} (hL : 6 ∣ L) : ∀ (k : ℕ) (y : ℤ) (E : ℕ), ¬ (3 : ℤ) ∣ y →
    (k + 2) * L ≤ E →
    (L / 3) ^ k * (L / 6) ≤
      #{z ∈ Fintype.piFinset (win (k + 1) L) | (3 : ℤ) ^ (k + 2) ∣ 2 ^ E * y - sumS (k + 1) z}
  | 0, y, E, hy, _ => by
      rw [card_filter_piFinset_last, init_win, win_last]
      refine le_of_eq ?_
      calc (L / 3) ^ 0 * (L / 6)
          = #{Z ∈ Ico ((0 + 1) * L) ((0 + 2) * L) | (9 : ℤ) ∣ 2 ^ E * y - (2 ^ Z + 3)} := by
            rw [count_base hL (by ring) E hy]
            ring
        _ = ∑ Z ∈ Ico ((0 + 1) * L) ((0 + 2) * L),
              if (9 : ℤ) ∣ 2 ^ E * y - (2 ^ Z + 3) then 1 else 0 := card_filter _ _
        _ = _ := by
            refine sum_congr rfl fun Z _ => ?_
            simp only [sumS_snoc, sumS_zero, mul_one, show (3 : ℤ) ^ (0 + 2) = 9 by norm_num,
              filter_const]
            split_ifs <;> simp
  | k + 1, y, E, hy, hE => by
      rw [card_filter_piFinset_last, init_win, win_last]
      simp only [sumS_snoc]
      set G := {Z ∈ Ico ((k + 1 + 1) * L) ((k + 1 + 2) * L) |
        (3 : ℤ) ∣ 2 ^ (E - Z) * y - 1 ∧ ¬ (9 : ℤ) ∣ 2 ^ (E - Z) * y - 1} with hG
      have hGc : #G = L / 3 := count_good hL (by ring) (le_of_eq_of_le (by ring) hE) hy
      have hfib : ∀ Z ∈ G, (L / 3) ^ k * (L / 6) ≤
          #{r ∈ Fintype.piFinset (win (k + 1) L) |
            (3 : ℤ) ^ (k + 1 + 2) ∣ 2 ^ E * y - (2 ^ Z + 3 * sumS (k + 1) r)} := by
        intro Z hZ
        rw [hG, mem_filter, mem_Ico] at hZ
        obtain ⟨⟨hZ1, hZ2⟩, h3, h9⟩ := hZ
        have hZE : Z ≤ E := le_trans hZ2.le (le_of_eq_of_le (by ring) hE)
        obtain ⟨y', hy'⟩ := h3
        have hy'3 : ¬ (3 : ℤ) ∣ y' := by
          rintro ⟨c, rfl⟩
          exact h9 ⟨c, by rw [hy']; ring⟩
        have hpowE : (2 : ℤ) ^ E = 2 ^ Z * 2 ^ (E - Z) := by
          rw [← pow_add, Nat.add_sub_cancel' hZE]
        have hcongr : ∀ r ∈ Fintype.piFinset (win (k + 1) L),
            (3 : ℤ) ^ (k + 1 + 2) ∣ 2 ^ E * y - (2 ^ Z + 3 * sumS (k + 1) r) ↔
              (3 : ℤ) ^ (k + 2) ∣ 2 ^ Z * y' - sumS (k + 1) r := by
          intro r _
          have he : (2 : ℤ) ^ E * y - (2 ^ Z + 3 * sumS (k + 1) r) =
              3 * (2 ^ Z * y' - sumS (k + 1) r) := by
            rw [hpowE, show (2 : ℤ) ^ Z * 2 ^ (E - Z) * y = 2 ^ Z * (2 ^ (E - Z) * y - 1) + 2 ^ Z
              by ring, hy']
            ring
          rw [he, show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ' (3 : ℤ) (k + 2),
            mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)]
        rw [filter_congr hcongr]
        exact count_valid hL k y' Z hy'3 (le_of_eq_of_le (by ring) hZ1)
      calc (L / 3) ^ (k + 1) * (L / 6) = #G * ((L / 3) ^ k * (L / 6)) := by rw [hGc]; ring
        _ = ∑ Z ∈ G, (L / 3) ^ k * (L / 6) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ Z ∈ G, #{r ∈ Fintype.piFinset (win (k + 1) L) |
              (3 : ℤ) ^ (k + 1 + 2) ∣ 2 ^ E * y - (2 ^ Z + 3 * sumS (k + 1) r)} :=
            sum_le_sum hfib
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- **C6.** Lower bound for the number of valid tuples of length `k + 2`. -/
theorem card_valid_ge {L : ℕ} (hL : 6 ∣ L) (k : ℕ) :
    L * ((L / 3) ^ k * (L / 6)) ≤
      #{x ∈ Fintype.piFinset (win (k + 2) L) | (3 : ℤ) ^ (k + 2) ∣ numer x} := by
  rw [card_filter_piFinset_last, init_win, win_last]
  simp only [numer, Fin.snoc_last, Fin.init_snoc]
  calc L * ((L / 3) ^ k * (L / 6))
      = ∑ Z ∈ Ico ((k + 1 + 1) * L) ((k + 1 + 2) * L), (L / 3) ^ k * (L / 6) := by
        rw [sum_const, Nat.card_Ico, smul_eq_mul]
        congr 1
        rw [show (k + 1 + 2) * L = (k + 1 + 1) * L + L by ring, Nat.add_sub_cancel_left]
    _ ≤ _ := by
        refine sum_le_sum fun Z hZ => ?_
        rw [mem_Ico] at hZ
        have := count_valid hL k 1 Z (by norm_num) (le_of_eq_of_le (by ring) hZ.1)
        simpa using this

end CollatzPosDens.Level.DesignP
