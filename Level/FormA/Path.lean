module

public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import CollatzPosDens.Definitions

/-!
# Design P: windows, the numerator, and the Collatz path

Tuples are `x : Fin s → ℕ`, coordinate `i` in the window `I_{i+1} = [(i+1)L, (i+2)L)`
(`win s L`). The partial sums `sumS` are defined recursively from the top coordinate down:
`sumS 0 _ = 1`, `sumS (n+1) z = 2^{z_last} + 3 · sumS n (init z)`, with closed form
`sumS n z = 3^n + ∑_{i<n} 3^{n-1-i} 2^{z i}` (`sumS_eq`). For `x : Fin (n+1) → ℕ` the Design P
numerator is `numer x = 2^{x_last} - sumS n (init x)`, i.e. `2^{X_s} - ∑_{m<s} 3^{s-1-m} 2^{X_m}`
with `X_0 = 0`.

* `path_of_dvd` (P2–P5 in one induction): if `3^(n+1) ∣ 2^E y - sumS n z` for `z` in the windows,
  `E ≥ (n+1)L` and odd `y`, then `M = (2^E y - sumS n z) / 3^(n+1)` is an odd natural number with
  `collatzAccel^[n+1] M = y` and `2^E y ≤ 4^(n+1) M`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.DesignP

/-- The windows `I_{i+1} = [(i+1)L, (i+2)L)`, `i : Fin n` (the cast `(i : ℕ)` is explicit). -/
def win (n L : ℕ) : Fin n → Finset ℕ := fun i => Ico (((i : ℕ) + 1) * L) (((i : ℕ) + 2) * L)

theorem init_win (n L : ℕ) : Fin.init (win (n + 1) L) = win n L := by
  funext i
  simp [Fin.init, win]

theorem win_last (n L : ℕ) : win (n + 1) L (Fin.last n) = Ico ((n + 1) * L) ((n + 2) * L) := by
  simp [win]

/-- Design P partial sums, recursively from the top coordinate. -/
def sumS : (n : ℕ) → (Fin n → ℕ) → ℤ
  | 0, _ => 1
  | n + 1, z => 2 ^ z (Fin.last n) + 3 * sumS n (Fin.init z)

theorem sumS_zero (z : Fin 0 → ℕ) : sumS 0 z = 1 := rfl

theorem sumS_succ (n : ℕ) (z : Fin (n + 1) → ℕ) :
    sumS (n + 1) z = 2 ^ z (Fin.last n) + 3 * sumS n (Fin.init z) := rfl

theorem sumS_snoc (n : ℕ) (r : Fin n → ℕ) (Z : ℕ) :
    sumS (n + 1) (Fin.snoc r Z : Fin (n + 1) → ℕ) = 2 ^ Z + 3 * sumS n r := by
  rw [sumS_succ, Fin.snoc_last, Fin.init_snoc]

theorem sumS_pos : ∀ (n : ℕ) (z : Fin n → ℕ), 0 < sumS n z
  | 0, _ => by simp [sumS]
  | n + 1, z => by
      have := sumS_pos n (Fin.init z)
      rw [sumS_succ]
      positivity

/-- Closed form `sumS n z = 3^n + ∑_{i<n} 3^{n-1-i} 2^{z i}`. -/
theorem sumS_eq : ∀ (n : ℕ) (z : Fin n → ℕ),
    sumS n z = 3 ^ n + ∑ i : Fin n, (3 : ℤ) ^ (n - 1 - (i : ℕ)) * 2 ^ z i
  | 0, _ => by simp [sumS]
  | n + 1, z => by
      rw [sumS_succ, sumS_eq n (Fin.init z), Fin.sum_univ_castSucc]
      have h : ∀ i : Fin n, (3 : ℤ) * (3 ^ (n - 1 - (i : ℕ)) * 2 ^ Fin.init z i) =
          3 ^ (n + 1 - 1 - ((Fin.castSucc i : Fin (n + 1)) : ℕ)) * 2 ^ z (Fin.castSucc i) := by
        intro i
        rw [← mul_assoc, ← pow_succ', Fin.val_castSucc]
        congr 2
        omega
      rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      ring

/-- The Design P numerator of `x : Fin (n+1) → ℕ`. -/
def numer {n : ℕ} (x : Fin (n + 1) → ℕ) : ℤ := 2 ^ x (Fin.last n) - sumS n (Fin.init x)

/-- One accelerated Collatz step: `3M + 1 = 2^d y` with `y` odd gives `collatzAccel M = y`. -/
theorem collatzAccel_of_eq {M y d : ℕ} (hy : Odd y) (h : 3 * M + 1 = 2 ^ d * y) :
    collatzAccel M = y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hy2 : ¬ 2 ∣ y := Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hy)
  have hv : padicValNat 2 (3 * M + 1) = d := by
    rw [h, padicValNat.mul (pow_ne_zero _ two_ne_zero) hy0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hy2, add_zero]
  rw [collatzAccel, hv, h, Nat.mul_div_cancel_left _ (pow_pos two_pos d)]

/-- From `3 ∣ 2^d y - 1` (`d ≥ 1`, `y` odd): the odd predecessor `y'`, `3y' + 1 = 2^d y`. -/
theorem pred_of_dvd {y d : ℕ} (hd : 1 ≤ d) (hy : Odd y) (h : (3 : ℤ) ∣ 2 ^ d * y - 1) :
    ∃ y' : ℕ, 3 * y' + 1 = 2 ^ d * y ∧ Odd y' := by
  have hpos : 1 ≤ 2 ^ d * y := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by positivity) hy.pos.ne')
  have heven : Even (2 ^ d * y) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right y
  have h' : 3 ∣ 2 ^ d * y - 1 := by
    have hc : ((2 ^ d * y - 1 : ℕ) : ℤ) = 2 ^ d * y - 1 := by
      rw [Nat.cast_sub hpos]
      push_cast
      ring
    rw [← hc] at h
    exact_mod_cast h
  obtain ⟨y', hy'⟩ := h'
  have hodd : Odd (3 * y') := by
    rw [← hy']
    exact Nat.Even.sub_odd hpos heven odd_one
  refine ⟨y', ?_, (Nat.odd_mul.1 hodd).2⟩
  generalize 2 ^ d * y = N at hpos hy' ⊢
  omega

theorem three_not_dvd_two_pow (n : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ n := fun h => by
  have := Int.prime_three.dvd_of_dvd_pow h
  norm_num at this

/-- **The Collatz path of a valid tuple** (P2–P5). -/
theorem path_of_dvd {L : ℕ} (hL : 1 ≤ L) : ∀ (n y E : ℕ) (z : Fin n → ℕ),
    z ∈ Fintype.piFinset (win n L) → (n + 1) * L ≤ E → Odd y →
    (3 : ℤ) ^ (n + 1) ∣ 2 ^ E * y - sumS n z →
    ∃ M : ℕ, (M : ℤ) * 3 ^ (n + 1) = 2 ^ E * y - sumS n z ∧ Odd M ∧
      collatzAccel^[n + 1] M = y ∧ 2 ^ E * y ≤ 4 ^ (n + 1) * M
  | 0, y, E, z, _, hE, hy, h => by
      simp only [sumS, zero_add, pow_one] at h ⊢
      have hE1 : 1 ≤ E := by nlinarith
      obtain ⟨M, hM, hMo⟩ := pred_of_dvd hE1 hy h
      have hMz := congrArg (Nat.cast : ℕ → ℤ) hM
      push_cast at hMz
      refine ⟨M, by linarith, hMo, ?_, ?_⟩
      · simp only [Function.iterate_one]
        exact collatzAccel_of_eq hy hM
      · have := hMo.pos
        generalize 2 ^ E * y = N at hM ⊢
        omega
  | n + 1, y, E, z, hz, hE, hy, h => by
      rw [Fin.mem_piFinset_iff_last_init, init_win, win_last, mem_Ico] at hz
      obtain ⟨⟨hZ1, hZ2⟩, hz'⟩ := hz
      set Z := z (Fin.last n) with hZdef
      have hZE : Z < E := lt_of_lt_of_le hZ2 (le_of_eq_of_le (by ring) hE)
      have hpowE : (2 : ℤ) ^ E = 2 ^ Z * 2 ^ (E - Z) := by
        rw [← pow_add, Nat.add_sub_cancel' hZE.le]
      have hsplit : (2 : ℤ) ^ E * y - sumS (n + 1) z =
          2 ^ Z * (2 ^ (E - Z) * y - 1) - 3 * sumS n (Fin.init z) := by
        rw [sumS_succ, hpowE]
        ring
      have h3 : (3 : ℤ) ∣ 2 ^ (E - Z) * y - 1 := by
        have h1 : (3 : ℤ) ∣ 2 ^ E * y - sumS (n + 1) z :=
          (dvd_pow_self 3 (Nat.succ_ne_zero _)).trans h
        rw [hsplit] at h1
        have h2 : (3 : ℤ) ∣ 2 ^ Z * (2 ^ (E - Z) * y - 1) := by
          have := dvd_add h1 (dvd_mul_right 3 (sumS n (Fin.init z)))
          simpa using this
        exact (Int.prime_three.dvd_or_dvd h2).resolve_left (three_not_dvd_two_pow Z)
      obtain ⟨y', hy', hy'o⟩ := pred_of_dvd (by omega : 1 ≤ E - Z) hy h3
      have hy'z := congrArg (Nat.cast : ℕ → ℤ) hy'
      push_cast at hy'z
      have hrec : (2 : ℤ) ^ E * y - sumS (n + 1) z = 3 * (2 ^ Z * y' - sumS n (Fin.init z)) := by
        rw [hsplit, show (2 : ℤ) ^ (E - Z) * y - 1 = 3 * y' by linarith]
        ring
      have h' : (3 : ℤ) ^ (n + 1) ∣ 2 ^ Z * y' - sumS n (Fin.init z) := by
        rw [hrec, pow_succ' (3 : ℤ) (n + 1)] at h
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 h
      obtain ⟨M, hM, hMo, hit, hlow⟩ := path_of_dvd hL n y' Z (Fin.init z) hz' hZ1 hy'o h'
      refine ⟨M, ?_, hMo, ?_, ?_⟩
      · rw [hrec, ← hM]
        ring
      · rw [Function.iterate_succ_apply', hit]
        exact collatzAccel_of_eq hy hy'
      · have h4 : 2 ^ E * y = 2 ^ Z * (3 * y' + 1) := by
          rw [hy', ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hZE.le]
        have hy'pos := hy'o.pos
        calc 2 ^ E * y = 2 ^ Z * (3 * y' + 1) := h4
          _ ≤ 2 ^ Z * (4 * y') := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (2 ^ Z * y') := by ring
          _ ≤ 4 * (4 ^ (n + 1) * M) := Nat.mul_le_mul_left _ hlow
          _ = 4 ^ (n + 1 + 1) * M := by ring

end CollatzPosDens.Level.DesignP
