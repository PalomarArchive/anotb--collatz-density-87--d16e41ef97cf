module

public import Level.KorobovProof.Counts
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Data.ZMod.Basic

/-!
# E2: the lifting lemma

Reconstruction §3, "Lifting lemma", and §7 item E2, proved without Hensel lifting.

* `aeval_esymm_eq_of_psum`: if `1, …, n` are units, equal power sums of degrees `1..n` force equal
  elementary symmetric functions (Newton's identities).
* `perm_of_psum_dvd`: for a prime `p > n`, two integer `n`-tuples, each pairwise distinct
  modulo `p`, whose power sums of degrees `1..n` agree modulo `p^n`, agree modulo `p^n`
  up to a permutation.
* `card_liftSet`: for a target `a`, at most `n! ∏_j p^(n-(j+1))` residue tuples modulo `p^n`,
  pairwise distinct modulo `p`, have `p^(j+1) ∣ m_j(r) - a_j` for every `j`.
* `card_lift_le`: the same count on `I^n` for a finite set `I` meeting each class modulo `p^n`
  in at most `K` points, with the extra factor `K^n`.
* `prod_pow_tri`: `∏_j p^(n-(j+1)) = p^(n(n-1)/2)`.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

/-- **Newton.** -/
theorem aeval_esymm_eq_of_psum {R : Type*} [CommRing R] {n : ℕ}
    (hunit : ∀ k : ℕ, 1 ≤ k → k ≤ n → IsUnit (k : R)) (r r' : Fin n → R)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → ∑ i, r i ^ j = ∑ i, r' i ^ j) :
    ∀ k, k ≤ n → aeval r (esymm (Fin n) R k) = aeval r' (esymm (Fin n) R k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [esymm_zero]
    have key : ∀ s : Fin n → R, (k : R) * aeval s (esymm (Fin n) R k) = (-1) ^ (k + 1) *
        ∑ a ∈ antidiagonal k with a.1 < k,
          (-1) ^ a.1 * aeval s (esymm (Fin n) R a.1) * ∑ i, s i ^ a.2 := by
      intro s
      have := congrArg (aeval s) (mul_esymm_eq_sum (Fin n) R k)
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast,
        MvPolynomial.psum, aeval_X]
        at this
      exact this
    have hsum : (∑ a ∈ antidiagonal k with a.1 < k,
          (-1) ^ a.1 * aeval r (esymm (Fin n) R a.1) * ∑ i, r i ^ a.2) =
        ∑ a ∈ antidiagonal k with a.1 < k,
          (-1) ^ a.1 * aeval r' (esymm (Fin n) R a.1) * ∑ i, r' i ^ a.2 := by
      refine sum_congr rfl fun a ha => ?_
      simp only [mem_filter, mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]
    apply (hunit k hk0 hk).mul_left_cancel
    rw [key r, key r', hsum]

/-- **Vieta**, evaluated. -/
theorem prod_sub_eq_sum_esymm {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R) (t : R) :
    ∏ i, (t - r i) =
      ∑ j ∈ range (n + 1), (-1) ^ j * (aeval r (esymm (Fin n) R j) * t ^ (n - j)) := by
  have h := congrArg (Polynomial.eval t) (Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map r))
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Multiset.card_map, card_val, card_univ, Fintype.card_fin] at h
  simp only [aeval_esymm_eq_multiset_esymm]
  exact h

/-- **Rigidity.** -/
theorem perm_of_psum_dvd {p n : ℕ} (hp : p.Prime) (hnp : n < p) (r r' : Fin n → ℤ)
    (hr : ∀ i k, i ≠ k → ¬ (p : ℤ) ∣ r i - r k) (hr' : ∀ i k, i ≠ k → ¬ (p : ℤ) ∣ r' i - r' k)
    (h : ∀ j : Fin n, (p : ℤ) ^ n ∣ zpsum n r j - zpsum n r' j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ l, (p : ℤ) ^ n ∣ r' l - r (σ l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun l => l.elim0⟩
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hunit : ∀ k : ℕ, 1 ≤ k → k ≤ n → IsUnit (k : ZMod (p ^ n)) := fun k hk1 hkn =>
    (ZMod.isUnit_iff_coprime k (p ^ n)).2
      ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm.pow_right n)
  have hps : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ∑ i, ((r i : ℤ) : ZMod (p ^ n)) ^ j = ∑ i, ((r' i : ℤ) : ZMod (p ^ n)) ^ j := by
    intro j hj1 hjn
    have hd := h ⟨j - 1, by omega⟩
    simp only [zpsum, Nat.sub_add_cancel hj1] at hd
    have : ((∑ i, r i ^ j - ∑ i, r' i ^ j : ℤ) : ZMod (p ^ n)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by push_cast; exact hd)
    push_cast at this
    exact sub_eq_zero.1 this
  have hes := aeval_esymm_eq_of_psum hunit _ _ hps
  have hprod : ∀ l, (p : ℤ) ^ n ∣ ∏ i, (r' l - r i) := by
    intro l
    have e1 := prod_sub_eq_sum_esymm (fun i => ((r i : ℤ) : ZMod (p ^ n)))
      ((r' l : ℤ) : ZMod (p ^ n))
    have e2 := prod_sub_eq_sum_esymm (fun i => ((r' i : ℤ) : ZMod (p ^ n)))
      ((r' l : ℤ) : ZMod (p ^ n))
    have e3 : ∏ i, (((r' l : ℤ) : ZMod (p ^ n)) - ((r' i : ℤ) : ZMod (p ^ n))) = 0 :=
      prod_eq_zero (mem_univ l) (sub_self _)
    have hz : ((∏ i, (r' l - r i) : ℤ) : ZMod (p ^ n)) = 0 := by
      push_cast
      rw [e1, ← e3, e2]
      refine sum_congr rfl fun j hj => ?_
      rw [hes j (by have := mem_range.1 hj; omega)]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
    push_cast at this
    exact this
  have hsel : ∀ l, ∃ i, (p : ℤ) ^ n ∣ r' l - r i ∧ (p : ℤ) ∣ r' l - r i := by
    intro l
    obtain ⟨i0, -, hi0⟩ :=
      (hpZ.dvd_finsetProd_iff _).1 ((dvd_pow_self _ (by omega)).trans (hprod l))
    refine ⟨i0, ?_, hi0⟩
    have hcop : IsCoprime (∏ i ∈ univ.erase i0, (r' l - r i)) ((p : ℤ) ^ n) := by
      refine IsCoprime.pow_right (IsCoprime.prod_left fun i hi => ?_)
      refine (hpZ.irreducible.coprime_iff_not_dvd.2 fun hd => ?_).symm
      have hne := ne_of_mem_erase hi
      apply hr i i0 hne
      have := dvd_sub hi0 hd
      rwa [show r' l - r i0 - (r' l - r i) = r i - r i0 by ring] at this
    have := hprod l
    rw [← mul_prod_erase _ _ (mem_univ i0)] at this
    exact hcop.symm.dvd_of_dvd_mul_right this
  choose σ hσ hσp using hsel
  have hinj : Function.Injective σ := by
    intro l l' hll
    by_contra hne
    apply hr' l l' hne
    have := dvd_sub (hσp l) (hσp l')
    rwa [hll, show r' l - r (σ l') - (r' l' - r (σ l')) = r' l - r' l' by ring] at this
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), hσ⟩

/-- `∏_{j<n} p^(n-(j+1)) = p^(n(n-1)/2)`. -/
theorem prod_pow_tri (p n : ℕ) : ∏ j : Fin n, p ^ (n - (j.1 + 1)) = p ^ (n * (n - 1) / 2) := by
  rw [prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => n - (j + 1)) n]
  have h1 : ∑ j ∈ range n, (n - (j + 1)) = ∑ j ∈ range n, j := by
    rw [← sum_range_reflect (fun j => j) n]
    exact sum_congr rfl fun j _ => by omega
  rw [h1]
  have := sum_range_id_mul_two n
  omega

/-- The admissible residue tuples modulo `p^n` for the target `a`. -/
def liftSet (p n : ℕ) (a : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  {r ∈ Fintype.piFinset (fun _ => Ico (0 : ℤ) ((p : ℤ) ^ n)) |
    (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ r i - r k) ∧ ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n r j - a j}

/-- Two integers in `[0, M)` congruent modulo `M` are equal. -/
theorem eq_of_dvd_Ico {M x y : ℤ} (hx : x ∈ Ico 0 M) (hy : y ∈ Ico 0 M) (h : M ∣ x - y) :
    x = y := by
  rw [mem_Ico] at hx hy
  have := Int.emod_emod_of_dvd x (dvd_refl M)
  have hxy : x % M = y % M := (Int.ModEq.symm (Int.modEq_of_dvd h))
  rwa [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at hxy

/-- **Residue count.** -/
theorem card_liftSet {p n : ℕ} (hp : p.Prime) (hnp : n < p) (a : Fin n → ℤ) :
    #(liftSet p n a) ≤ n ! * ∏ j : Fin n, p ^ (n - (j.1 + 1)) := by
  classical
  set E : (Fin n → ℤ) → (Fin n → ℤ) := fun r j =>
    ((zpsum n r j - a j) / (p : ℤ) ^ (j.1 + 1)) % (p : ℤ) ^ (n - (j.1 + 1))
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have himg : (liftSet p n a).image E ⊆
      Fintype.piFinset (fun j : Fin n => Ico (0 : ℤ) ((p : ℤ) ^ (n - (j.1 + 1)))) := by
    intro e he
    obtain ⟨r, -, rfl⟩ := mem_image.1 he
    refine Fintype.mem_piFinset.2 fun j => mem_Ico.2 ⟨Int.emod_nonneg _ ?_, Int.emod_lt_of_pos _ ?_⟩
    · exact (pow_pos hp0 _).ne'
    · exact pow_pos hp0 _
  have hcard : #(Fintype.piFinset (fun j : Fin n => Ico (0 : ℤ) ((p : ℤ) ^ (n - (j.1 + 1))))) =
      ∏ j : Fin n, p ^ (n - (j.1 + 1)) := by
    rw [Fintype.card_piFinset]
    refine prod_congr rfl fun j _ => ?_
    rw [Int.card_Ico, sub_zero]
    exact_mod_cast Int.toNat_natCast _
  refine (card_le_mul_card_image _ (n !) ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card himg).trans hcard.le))
  intro e he
  obtain ⟨r0, hr0, rfl⟩ := mem_image.1 he
  have hr0' := mem_filter.1 hr0
  calc #{r ∈ liftSet p n a | E r = E r0}
      ≤ #((univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) => r0 ∘ ⇑σ) := by
        refine card_le_card fun r hr => ?_
        obtain ⟨hrL, hrE⟩ := mem_filter.1 hr
        have hrL' := mem_filter.1 hrL
        have hdiff : ∀ j : Fin n, (p : ℤ) ^ n ∣ zpsum n r0 j - zpsum n r j := by
          intro j
          obtain ⟨q, hq⟩ := hrL'.2.2 j
          obtain ⟨q0, hq0⟩ := hr0'.2.2 j
          have hpj : (p : ℤ) ^ (j.1 + 1) ≠ 0 := (pow_pos hp0 _).ne'
          have hE := congrFun hrE j
          simp only [E, hq, hq0, Int.mul_ediv_cancel_left _ hpj] at hE
          have hM : (p : ℤ) ^ (n - (j.1 + 1)) ∣ q0 - q := Int.ModEq.dvd hE
          have hsplit : zpsum n r0 j - zpsum n r j = (p : ℤ) ^ (j.1 + 1) * (q0 - q) := by
            linear_combination hq0 - hq
          have hn : (p : ℤ) ^ n = (p : ℤ) ^ (j.1 + 1) * (p : ℤ) ^ (n - (j.1 + 1)) := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit, hn]
          exact mul_dvd_mul_left _ hM
        obtain ⟨σ, hσ⟩ := perm_of_psum_dvd hp hnp r0 r hr0'.2.1 hrL'.2.1 hdiff
        refine mem_image.2 ⟨σ, mem_univ _, funext fun l => ?_⟩
        exact (eq_of_dvd_Ico (Fintype.mem_piFinset.1 hrL'.1 l)
          (Fintype.mem_piFinset.1 hr0'.1 (σ l)) (hσ l)).symm
    _ ≤ #(univ : Finset (Equiv.Perm (Fin n))) := card_image_le
    _ = n ! := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **Lifting lemma on a set.** -/
theorem card_lift_le {p n : ℕ} (hp : p.Prime) (hnp : n < p) (a : Fin n → ℤ) (I : Finset ℤ) (K : ℕ)
    (hK : ∀ c, #{x ∈ I | x % (p : ℤ) ^ n = c} ≤ K) :
    #{z ∈ tup n I | (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ z i - z k) ∧
        ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n z j - a j} ≤
      n ! * (∏ j : Fin n, p ^ (n - (j.1 + 1))) * K ^ n := by
  classical
  set M : ℤ := (p : ℤ) ^ n
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hM0 : 0 < M := pow_pos hp0 n
  set ρ : (Fin n → ℤ) → (Fin n → ℤ) := fun z i => z i % M
  have hmod : ∀ x : ℤ, M ∣ x % M - x := fun x => by
    rw [Int.emod_def]
    exact ⟨-(x / M), by ring⟩
  have himg : ({z ∈ tup n I | (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ z i - z k) ∧
        ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n z j - a j}).image ρ ⊆ liftSet p n a := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
    obtain ⟨-, hzd, hzs⟩ := mem_filter.1 hz
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
      mem_Ico.2 ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩, ?_, ?_⟩
    · intro i k hik hd
      apply hzd i k hik
      have hpM : (p : ℤ) ∣ M := dvd_pow_self _ (by have := i.2; omega)
      have := dvd_sub hd (dvd_sub (hpM.trans (hmod (z i))) (hpM.trans (hmod (z k))))
      rwa [show z i % M - z k % M - (z i % M - z i - (z k % M - z k)) = z i - z k by ring]
        at this
    · intro j
      have hjM : (p : ℤ) ^ (j.1 + 1) ∣ M := pow_dvd_pow _ (by omega)
      have h1 : M ∣ zpsum n (ρ z) j - zpsum n z j := by
        simp only [zpsum, ρ, ← sum_sub_distrib]
        exact dvd_sum fun i _ => (hmod (z i)).trans (sub_dvd_pow_sub_pow _ _ _)
      have := dvd_add (hjM.trans h1) (hzs j)
      rwa [sub_add_sub_cancel] at this
  have hfib : ∀ r ∈ ({z ∈ tup n I | (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ z i - z k) ∧
        ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n z j - a j}).image ρ,
      #{z ∈ {z ∈ tup n I | (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ z i - z k) ∧
        ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n z j - a j} | ρ z = r} ≤ K ^ n := by
    intro r _
    calc _ ≤ #(Fintype.piFinset fun i => {x ∈ I | x % M = r i}) := by
          refine card_le_card fun z hz => ?_
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          have hzI := Fintype.mem_piFinset.1 (mem_filter.1 hz1).1
          exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨hzI i, congrFun hz2 i⟩
      _ = ∏ i : Fin n, #{x ∈ I | x % M = r i} := Fintype.card_piFinset _
      _ ≤ K ^ n := by
          simpa using prod_le_pow_card univ (fun i : Fin n => #{x ∈ I | x % M = r i}) K
            fun i _ => hK (r i)
  calc _ ≤ K ^ n * #(({z ∈ tup n I | (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ z i - z k) ∧
        ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n z j - a j}).image ρ) :=
        card_le_mul_card_image _ _ hfib
    _ ≤ K ^ n * #(liftSet p n a) := Nat.mul_le_mul_left _ (card_le_card himg)
    _ ≤ K ^ n * (n ! * ∏ j : Fin n, p ^ (n - (j.1 + 1))) :=
        Nat.mul_le_mul_left _ (card_liftSet hp hnp a)
    _ = _ := by ring

/-- Points of `[lo, lo + P)` in one class modulo `M`. -/
theorem card_class_Ico_le (lo : ℤ) (P : ℕ) {M : ℤ} (hM : 0 < M) (c : ℤ) :
    #{x ∈ Ico lo (lo + P) | x % M = c} ≤ ((P - 1 : ℤ) / M + 1).toNat := by
  classical
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  refine (card_le_card_of_injOn (fun x => ((x - lo) / M).toNat)
    (t := range ((P - 1 : ℤ) / M + 1).toNat) ?_ ?_).trans (by simp)
  · intro x hx
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx
    simp only [coe_range, Set.mem_Iio]
    have h0 : 0 ≤ (x - lo) / M := Int.ediv_nonneg (by linarith) hM.le
    have h1 : (x - lo) / M ≤ (P - 1 : ℤ) / M := Int.ediv_le_ediv hM (by linarith)
    omega
  · intro x hx y hy hxy
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx hy
    have h0 : 0 ≤ (x - lo) / M := Int.ediv_nonneg (by linarith) hM.le
    have h0' : 0 ≤ (y - lo) / M := Int.ediv_nonneg (by linarith) hM.le
    have hq : (x - lo) / M = (y - lo) / M := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hxy
      simp only [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] at this
      exact this
    have hr : (x - lo) % M = (y - lo) % M := by
      have : x % M = y % M := hx.2.trans hy.2.symm
      exact Int.ModEq.sub_right lo this
    have ex := Int.emod_def (x - lo) M
    have ey := Int.emod_def (y - lo) M
    rw [hq, hr] at ex
    linarith

end CollatzPosDens.Level.KorobovProof
