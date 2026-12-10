module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Additive characters mod `3^t` with integer arguments

* `e3 t z = exp (2πi z / 3^t)`, with `e3_add`, `e3_neg` (conjugate), `norm_e3`, `e3_sum`.
* `e3_pow_mul` (E1): `e3 (t + k) (3^k z) = e3 t z`.
* `sum_range_e3_mul` (F1): `∑_{c < 3^t} e3 t (c z) = 3^t [3^t ∣ z]`.
* `two_pow_ne_one` (order of `2`, lower half of O1): `2^d ≠ 1` in `ZMod (3^(n+1))` for
  `0 < d < 2·3^n`.
* `parseval` (F2): for `¬ 3 ∣ u` and a window of length `L ≤ 2·3^(Q-1)`,
  `∑_{c < 3^Q} ‖∑_{X ∈ window} e3 Q (c u 2^X)‖^2 = 3^Q L`.

Everything is stated for a variable exponent, so no power of `3` is ever evaluated.
-/

@[expose] public section

open Finset Complex Real

namespace CollatzPosDens.Level.DesignP

/-- The additive character `z ↦ exp (2πi z / 3^t)` on `ℤ`, through `ZMod (3^t)`. -/
noncomputable def e3 (t : ℕ) (z : ℤ) : ℂ := ZMod.stdAddChar ((z : ZMod (3 ^ t)))

theorem e3_add (t : ℕ) (a b : ℤ) : e3 t (a + b) = e3 t a * e3 t b := by
  simp only [e3, Int.cast_add, AddChar.map_add_eq_mul]

theorem e3_neg (t : ℕ) (a : ℤ) : e3 t (-a) = (starRingEnd ℂ) (e3 t a) := by
  simp only [e3, Int.cast_neg, AddChar.map_neg_eq_conj]

theorem norm_e3 (t : ℕ) (a : ℤ) : ‖e3 t a‖ = 1 := by
  simp only [e3, AddChar.norm_apply]

theorem e3_sum {ι : Type*} (s : Finset ι) (t : ℕ) (f : ι → ℤ) :
    e3 t (∑ i ∈ s, f i) = ∏ i ∈ s, e3 t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e3]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, e3_add, ih]

theorem e3_eq_exp (t : ℕ) (z : ℤ) : e3 t z = Complex.exp (2 * π * I * z / 3 ^ t) := by
  rw [e3, ZMod.stdAddChar_coe]
  push_cast
  rfl

/-- **E1.** `e3 (t + k) (3^k z) = e3 t z`. -/
theorem e3_pow_mul {T t k : ℕ} (h : T = t + k) (z : ℤ) : e3 T (3 ^ k * z) = e3 t z := by
  subst h
  rw [e3_eq_exp, e3_eq_exp, pow_add]
  congr 1
  push_cast
  have h3 : (3 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3' : (3 : ℂ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- **F1.** Orthogonality over `c < 3^t`. -/
theorem sum_range_e3_mul (t : ℕ) (z : ℤ) :
    ∑ c ∈ range (3 ^ t), e3 t (c * z) = if (3 : ℤ) ^ t ∣ z then (3 ^ t : ℂ) else 0 := by
  have h := AddChar.sum_mulShift ((z : ZMod (3 ^ t))) (ZMod.isPrimitive_stdAddChar (3 ^ t))
  have h2 : ∑ c ∈ range (3 ^ t), e3 t (c * z) =
      ∑ x : ZMod (3 ^ t), ZMod.stdAddChar (x * (z : ZMod (3 ^ t))) := by
    refine Finset.sum_nbij' (fun c => (c : ZMod (3 ^ t))) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro c _
      exact mem_coe.2 (mem_univ _)
    · intro x _
      exact mem_coe.2 (mem_range.2 (ZMod.val_lt x))
    · intro c hc
      exact ZMod.val_cast_of_lt (mem_range.1 hc)
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro c _
      simp [e3]
  rw [h2, h, ZMod.card]
  by_cases hz : (3 : ℤ) ^ t ∣ z
  · have h0 : (z : ZMod (3 ^ t)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z (3 ^ t)).2 (by exact_mod_cast hz)
    simp [h0, hz]
  · have h0 : (z : ZMod (3 ^ t)) ≠ 0 := fun h0 =>
      hz (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd z (3 ^ t)).1 h0)
    simp [h0, hz]

/-- **Order of `2` mod `3^(n+1)`** (the half of O1 used here): `2^d ≠ 1` for `0 < d < 2·3^n`. -/
theorem two_pow_ne_one {n d : ℕ} (hd0 : 0 < d) (hd : d < 2 * 3 ^ n) :
    (2 : ZMod (3 ^ (n + 1))) ^ d ≠ 1 := by
  intro h
  have h3 : (2 : ZMod 3) ^ d = 1 := by
    have := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)) h
    rwa [map_pow, map_one, map_ofNat] at this
  have heven : Even d := by
    have h21 : (2 : ZMod 3) = -1 := by decide
    rw [h21] at h3
    exact (neg_one_pow_eq_one_iff_even (by decide)).1 h3
  obtain ⟨e, rfl⟩ := heven
  have h4 : (4 : ZMod (3 ^ (n + 1))) ^ e = 1 := by
    rw [show (4 : ZMod (3 ^ (n + 1))) = 2 ^ 2 by norm_num, ← pow_mul, two_mul]
    exact h
  have hord : orderOf (4 : ZMod (3 ^ (n + 1))) = 3 ^ n := by
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) n
    rwa [show (1 + ((3 : ℕ) : ZMod (3 ^ (n + 1)))) = 4 by norm_num] at this
  have hdvd := orderOf_dvd_of_pow_eq_one h4
  rw [hord] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Distinct exponents in a window shorter than the order of `2` give distinct powers. -/
theorem eq_of_three_pow_dvd {Q : ℕ} (hQ : 1 ≤ Q) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) {x₀ L X X' : ℕ}
    (hL : L ≤ 2 * 3 ^ (Q - 1)) (hX : X ∈ Ico x₀ (x₀ + L)) (hX' : X' ∈ Ico x₀ (x₀ + L))
    (h : (3 : ℤ) ^ Q ∣ u * (2 ^ X - 2 ^ X')) : X = X' := by
  have h1 : (3 : ℤ) ^ Q ∣ 2 ^ X - 2 ^ X' := Int.prime_three.pow_dvd_of_dvd_mul_left Q hu h
  have h2 : ((2 : ZMod (3 ^ Q)) ^ X) = 2 ^ X' := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ X - 2 ^ X') (3 ^ Q)).2 (by exact_mod_cast h1)
    push_cast at this
    exact sub_eq_zero.1 this
  obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hL
  have hunit : IsUnit (2 : ZMod (3 ^ (n + 1))) := by
    have := (ZMod.isUnit_iff_coprime 2 (3 ^ (n + 1))).2
      (Nat.Coprime.pow_right _ (by norm_num))
    simpa using this
  simp only [mem_Ico] at hX hX'
  -- reduce to `X ≤ X'`
  have key : ∀ a b : ℕ, a ≤ b → b < a + 2 * 3 ^ n →
      (2 : ZMod (3 ^ (n + 1))) ^ a = 2 ^ b → a = b := by
    intro a b hab hb hpow
    have hc : (2 : ZMod (3 ^ (n + 1))) ^ a * 2 ^ (b - a) = 2 ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hab, mul_one]
      exact hpow.symm
    have h1 := (hunit.pow a).mul_left_cancel hc
    by_contra hne
    exact two_pow_ne_one (by omega) (by omega) h1
  rcases le_total X X' with hle | hle
  · exact key X X' hle (by omega) h2
  · exact (key X' X hle (by omega) h2.symm).symm

/-- **F2 (Parseval for a window).** -/
theorem parseval {Q : ℕ} (hQ : 1 ≤ Q) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (x₀ L : ℕ)
    (hL : L ≤ 2 * 3 ^ (Q - 1)) :
    ∑ c ∈ range (3 ^ Q), ‖∑ X ∈ Ico x₀ (x₀ + L), e3 Q ((c : ℤ) * u * 2 ^ X)‖ ^ 2 =
      3 ^ Q * L := by
  apply Complex.ofReal_injective
  push_cast
  calc ∑ c ∈ range (3 ^ Q), ((‖∑ X ∈ Ico x₀ (x₀ + L), e3 Q ((c : ℤ) * u * 2 ^ X)‖ : ℂ)) ^ 2
      = ∑ c ∈ range (3 ^ Q), ∑ X ∈ Ico x₀ (x₀ + L), ∑ X' ∈ Ico x₀ (x₀ + L),
          e3 Q ((c : ℤ) * (u * (2 ^ X - 2 ^ X'))) := by
        refine sum_congr rfl fun c _ => ?_
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
        refine sum_congr rfl fun X _ => sum_congr rfl fun X' _ => ?_
        rw [← e3_neg, ← e3_add]
        ring_nf
    _ = ∑ X ∈ Ico x₀ (x₀ + L), ∑ X' ∈ Ico x₀ (x₀ + L), ∑ c ∈ range (3 ^ Q),
          e3 Q ((c : ℤ) * (u * (2 ^ X - 2 ^ X'))) := by
        rw [sum_comm]
        refine sum_congr rfl fun X _ => ?_
        rw [sum_comm]
    _ = ∑ X ∈ Ico x₀ (x₀ + L), ∑ X' ∈ Ico x₀ (x₀ + L), if X = X' then (3 ^ Q : ℂ) else 0 := by
        refine sum_congr rfl fun X hX => sum_congr rfl fun X' hX' => ?_
        rw [sum_range_e3_mul]
        refine if_congr ⟨fun h => eq_of_three_pow_dvd hQ hu hL hX hX' h, ?_⟩ rfl rfl
        rintro rfl
        simp
    _ = 3 ^ Q * L := by
        have hin : ∀ X ∈ Ico x₀ (x₀ + L),
            (∑ X' ∈ Ico x₀ (x₀ + L), if X = X' then (3 ^ Q : ℂ) else 0) = 3 ^ Q :=
          fun X hX => by simp [sum_ite_eq, hX]
        rw [sum_congr rfl hin, sum_const, Nat.card_Ico]
        simp [nsmul_eq_mul, mul_comm]

end CollatzPosDens.Level.DesignP
