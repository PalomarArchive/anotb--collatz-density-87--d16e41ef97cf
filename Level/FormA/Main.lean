module

public import Level.Defs
public import Level.FormA.Cover

/-!
# Form A from window bounds

* `hit_of_windowBound` (general `q`): window bounds for blocks `1..s-2` and the product criterion
  give, for every `y : ResidueGroup q`, an odd `M` with `2^66176 < M < 2^H`,
  `collatzAccel^[s] M = 1` and `M ≡ y (mod 3^q)`.
* `formA_of_windowBound_blocks`: the same at `q = conductor`, i.e. `FormA H R`.
* `formA_of_windowBound`: uniform `δ`, the form both routes use.

`M` is `numer x / 3^s` for the tuple `x` given by `cover_of_windowBound`; its path is
`path_of_dvd` with top value `1`.

The residue is written in `ResidueGroup q` (not `ZMod (3 ^ q)`), so that the instantiation at
`q = conductor` is syntactically `FormA`; with the other spelling the kernel compares two instance
paths, unfolds `conductor` and refuses to evaluate `3 ^ conductor`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.DesignP

/-- **Every residue is hit** (general `q`). -/
theorem hit_of_windowBound {q s L H R : ℕ} (δ : ℕ → ℝ) (hs : 2 ≤ s) (hL6 : 6 ∣ L)
    (hLQ : L ≤ 2 * 3 ^ (q + s - 1)) (hδ : ∀ m, 0 ≤ δ m)
    (hW : ∀ m ∈ Icc 1 (s - 2), ∀ t, m + 2 ≤ t → t ≤ q + m + 1 → WindowBound t L (δ m))
    (hcrit : ∏ m ∈ Icc 1 (s - 2), (3 * δ m) < (L : ℝ) / (6 * 3 ^ q))
    (hH : (s + 1) * L ≤ H) (hR : s ≤ R) (hlow : 66176 + 2 * s < s * L) (y : ResidueGroup q) :
    ∃ M r : ℕ, Odd M ∧ 2 ^ 66176 < M ∧ M < 2 ^ H ∧ r ≤ R ∧ collatzAccel^[r] M = 1 ∧
      (M : ResidueGroup q) = y := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hW hcrit
  have hLQ' : L ≤ 2 * 3 ^ (q + k + 1) := by
    rwa [show q + (k + 2) - 1 = q + k + 1 by omega] at hLQ
  obtain ⟨x, hx, hmod⟩ := cover_of_windowBound δ hL6 hLQ' hδ hW hcrit y
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      simp at hlow
    · exact h
  -- the valid tuple
  have hdvd : (3 : ℤ) ^ (q + (k + 2)) ∣ 3 ^ (k + 2) * (y.val : ℤ) - numer x := hmod.dvd
  have hvalid : (3 : ℤ) ^ (k + 2) ∣ numer x := by
    have h1 : (3 : ℤ) ^ (k + 2) ∣ 3 ^ (k + 2) * (y.val : ℤ) - numer x :=
      (pow_dvd_pow 3 (by omega)).trans hdvd
    exact (dvd_sub_right (dvd_mul_right _ _)).1 h1
  rw [Fin.mem_piFinset_iff_last_init, init_win, win_last, mem_Ico] at hx
  obtain ⟨⟨hE1, hE2⟩, hz⟩ := hx
  set E := x (Fin.last (k + 1)) with hEdef
  have hpath : (3 : ℤ) ^ (k + 1 + 1) ∣ 2 ^ E * (1 : ℕ) - sumS (k + 1) (Fin.init x) := by
    simpa [numer] using hvalid
  obtain ⟨M, hM, hMo, hit, hlowM⟩ := path_of_dvd hL1 (k + 1) 1 E (Fin.init x) hz hE1 odd_one hpath
  refine ⟨M, k + 2, hMo, ?_, ?_, hR, hit, ?_⟩
  · -- lower bound: 2^(sL) ≤ 2^E ≤ 4^s M
    have h1 : 2 ^ ((k + 2) * L) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) (le_of_eq_of_le (by ring) hE1)
    have h2 : 2 ^ (66176 + 2 * (k + 2)) < 2 ^ ((k + 2) * L) :=
      Nat.pow_lt_pow_right (by norm_num) hlow
    have h4 : (4 : ℕ) ^ (k + 1 + 1) = 2 ^ (2 * (k + 2)) := by
      rw [pow_mul]
      norm_num
    rw [mul_one, h4] at hlowM
    rw [pow_add, mul_comm] at h2
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 (le_trans h1 hlowM))
  · -- upper bound: M ≤ M 3^s < 2^E ≤ 2^H
    have hS := sumS_pos (k + 1) (Fin.init x)
    have h1 : (M : ℤ) * 3 ^ (k + 1 + 1) < 2 ^ E := by
      rw [hM]
      push_cast
      linarith
    have h2 : (M : ℤ) ≤ M * 3 ^ (k + 1 + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    have h3 : M < 2 ^ E := by exact_mod_cast lt_of_le_of_lt h2 h1
    have hEH : E ≤ H := by
      have : (k + 1 + 2) * L ≤ H := le_of_eq_of_le (by ring) hH
      omega
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) hEH)
  · -- residue: 3^(q+s) ∣ 3^s (y - M) gives 3^q ∣ y - M
    have hnum : numer x = (M : ℤ) * 3 ^ (k + 2) := by
      rw [hM]
      simp [numer, hEdef]
    rw [hnum, show (3 : ℤ) ^ (k + 2) * (y.val : ℤ) - M * 3 ^ (k + 2) =
      3 ^ (k + 2) * ((y.val : ℤ) - M) by ring, pow_add, mul_comm ((3 : ℤ) ^ q)] at hdvd
    have hq : (3 : ℤ) ^ q ∣ (y.val : ℤ) - M :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 hdvd
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (M : ℤ) (y.val : ℤ) (3 ^ q)).2
      (by exact_mod_cast hq)
    simpa using this

/-- **Form A from blockwise window bounds** (`q = conductor`). -/
theorem formA_of_windowBound_blocks {s L H R : ℕ} (δ : ℕ → ℝ) (hs : 2 ≤ s) (hL6 : 6 ∣ L)
    (hLQ : L ≤ 2 * 3 ^ (conductor + s - 1)) (hδ : ∀ m, 0 ≤ δ m)
    (hW : ∀ m ∈ Icc 1 (s - 2), ∀ t, m + 2 ≤ t → t ≤ conductor + m + 1 → WindowBound t L (δ m))
    (hcrit : ∏ m ∈ Icc 1 (s - 2), (3 * δ m) < (L : ℝ) / (6 * 3 ^ conductor))
    (hH : (s + 1) * L ≤ H) (hR : s ≤ R) (hlow : 66176 + 2 * s < s * L) : FormA H R :=
  fun y => hit_of_windowBound δ hs hL6 hLQ hδ hW hcrit hH hR hlow y

/-- **Form A from a uniform window bound**. -/
theorem formA_of_windowBound {s L H R : ℕ} {δ : ℝ} (hs : 3 ≤ s) (hL6 : 6 ∣ L)
    (hLQ : L ≤ 2 * 3 ^ (conductor + s - 1)) (hδ : 0 ≤ δ)
    (hW : ∀ t, 3 ≤ t → t ≤ conductor + s - 1 → WindowBound t L δ)
    (hcrit : (3 * δ) ^ (s - 2) < (L : ℝ) / (6 * 3 ^ conductor))
    (hH : (s + 1) * L ≤ H) (hR : s ≤ R) (hlow : 66176 + 2 * s < s * L) : FormA H R := by
  refine formA_of_windowBound_blocks (fun _ => δ) (by omega) hL6 hLQ (fun _ => hδ) ?_ ?_ hH hR hlow
  · intro m hm t ht1 ht2
    rw [mem_Icc] at hm
    exact hW t (by omega) (by omega)
  · rwa [prod_const, Nat.card_Icc, Nat.add_sub_cancel]

end CollatzPosDens.Level.DesignP
