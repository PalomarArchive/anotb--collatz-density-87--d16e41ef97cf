module

public import Level.KorobovProof.Tuples

/-!
# E1: shifted counts on finite sets of integers

Reconstruction §3, "Orthogonality", in counting form, and §7 item E1.

* `zpsum n z = (∑_i z_i^(j+1))_{j<n}` for integer tuples, `tup m A = A^m`,
  `Jset n m A = #{(z, z') ∈ A^m × A^m | m(z) = m(z')}`, and the inhomogeneous count
  `Dset n m A d = #{(z, z') | m(z) = m(z') + d}`.
* `Jset_mono`: monotone in `A`.
* `zpsum_add_const`, `zpsum_affine_eq_iff`: equal power sums through degree `n` are invariant under
  a common translation (binomial theorem) and a nonzero dilation.
* `Jset_image_affine_le`: `J` of an affine image `c + pA` (`p ≠ 0`) is at most `J` of `A`.
* `Dset_le_Jset`: the inhomogeneous count is at most `J` (`∑_v N(v)N(v-d) ≤ ∑_v N(v)²`).
* `Jset_add_le`: `J_{k+m}(A) ≤ #A^(2k) J_m(A)`.
* `Jset_Icc_eq_vinoJ`: `Jset n k [1, X] = vinoJ n k X`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.KorobovProof

/-- Integer power sums: axis `j < n` carries degree `j + 1`. -/
def zpsum (n : ℕ) {m : ℕ} (z : Fin m → ℤ) : Fin n → ℤ := fun j => ∑ i, z i ^ (j.1 + 1)

/-- `A^m`. -/
def tup (m : ℕ) (A : Finset ℤ) : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => A

/-- `J_{m,n}(A)`. -/
def Jset (n m : ℕ) (A : Finset ℤ) : ℕ :=
  #{p ∈ tup m A ×ˢ tup m A | zpsum n p.1 = zpsum n p.2}

/-- The inhomogeneous count with moment difference `d`. -/
def Dset (n m : ℕ) (A : Finset ℤ) (d : Fin n → ℤ) : ℕ :=
  #{p ∈ tup m A ×ˢ tup m A | zpsum n p.1 = zpsum n p.2 + d}

theorem card_tup (m : ℕ) (A : Finset ℤ) : #(tup m A) = #A ^ m := by
  simp [tup, Fintype.card_piFinset]

theorem tup_mono {m : ℕ} {A B : Finset ℤ} (h : A ⊆ B) : tup m A ⊆ tup m B :=
  Fintype.piFinset_subset _ _ fun _ => h

theorem Jset_mono {n m : ℕ} {A B : Finset ℤ} (h : A ⊆ B) : Jset n m A ≤ Jset n m B := by
  refine card_le_card fun p hp => ?_
  simp only [mem_filter, mem_product] at hp ⊢
  exact ⟨⟨tup_mono h hp.1.1, tup_mono h hp.1.2⟩, hp.2⟩

/-- **Translation.** -/
theorem zpsum_add_const {n m : ℕ} {z z' : Fin m → ℤ} (h : zpsum n z = zpsum n z') (c : ℤ) :
    zpsum n (fun i => z i + c) = zpsum n (fun i => z' i + c) := by
  funext j
  simp only [zpsum, add_pow, sum_comm (s := (univ : Finset (Fin m)))]
  refine sum_congr rfl fun l hl => ?_
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
  congr 2
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp
  · have hlj : l - 1 < n := by
      have := mem_range.1 hl
      omega
    have := congrFun h ⟨l - 1, hlj⟩
    simp only [zpsum, Nat.sub_add_cancel hl0] at this
    exact this

/-- **Translation and dilation.** -/
theorem zpsum_affine_eq_iff {n m : ℕ} (c p : ℤ) (hp : p ≠ 0) (z z' : Fin m → ℤ) :
    zpsum n (fun i => c + p * z i) = zpsum n (fun i => c + p * z' i) ↔
      zpsum n z = zpsum n z' := by
  have hdil : ∀ w : Fin m → ℤ, zpsum n (fun i => p * w i) = fun j => p ^ (j.1 + 1) * zpsum n w j :=
    fun w => funext fun j => by simp only [zpsum, mul_pow, mul_sum]
  constructor
  · intro h
    have h1 := zpsum_add_const h (-c)
    simp only [show ∀ x : ℤ, c + p * x + -c = p * x from fun x => by ring] at h1
    rw [hdil, hdil] at h1
    funext j
    exact mul_left_cancel₀ (pow_ne_zero _ hp) (congrFun h1 j)
  · intro h
    have h1 : zpsum n (fun i => p * z i) = zpsum n (fun i => p * z' i) := by
      rw [hdil, hdil, h]
    have h2 := zpsum_add_const h1 c
    simpa only [add_comm _ c] using h2

/-- **Affine images.** `J(c + pA) ≤ J(A)` for `p ≠ 0`. -/
theorem Jset_image_affine_le {n m : ℕ} (c p : ℤ) (hp : p ≠ 0) (A : Finset ℤ) :
    Jset n m (A.image fun u => c + p * u) ≤ Jset n m A := by
  classical
  refine card_le_card_of_surjOn
    (fun q : (Fin m → ℤ) × (Fin m → ℤ) => ((fun i => c + p * q.1 i), (fun i => c + p * q.2 i))) ?_
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, tup, Fintype.mem_piFinset,
      mem_image] at hq
    choose u hu hue using hq.1.1
    choose u' hu' hue' using hq.1.2
    refine ⟨(u, u'), ?_, ?_⟩
    · simp only [mem_coe, mem_filter, mem_product, tup, Fintype.mem_piFinset]
      refine ⟨⟨hu, hu'⟩, (zpsum_affine_eq_iff c p hp u u').1 ?_⟩
      have e1 : (fun i => c + p * u i) = q.1 := funext hue
      have e2 : (fun i => c + p * u' i) = q.2 := funext hue'
      rw [e1, e2]
      exact hq.2
    · ext i
      · exact hue i
      · exact hue' i

/-- `#{z ∈ A^m | m(z) = v}`. -/
def fib (n m : ℕ) (A : Finset ℤ) (v : Fin n → ℤ) : ℕ := #{z ∈ tup m A | zpsum n z = v}

theorem Jset_eq_sum_fib (n m : ℕ) (A : Finset ℤ) :
    Jset n m A = ∑ v ∈ (tup m A).image (zpsum n), fib n m A v ^ 2 := by
  classical
  rw [Jset, card_eq_sum_card_fiberwise (f := fun p => zpsum n p.1)
    (t := (tup m A).image (zpsum n))
    fun p hp => mem_image_of_mem _ (mem_product.1 (mem_filter.1 hp).1).1]
  refine sum_congr rfl fun v _ => ?_
  rw [sq, fib, ← card_product]
  congr 1
  ext ⟨z, z'⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hz, hz'⟩, he⟩, rfl⟩
    exact ⟨⟨hz, rfl⟩, hz', he.symm⟩
  · rintro ⟨⟨hz, rfl⟩, hz', he⟩
    exact ⟨⟨⟨hz, hz'⟩, he.symm⟩, rfl⟩

/-- **Inhomogeneous count.** `#{m(z) = m(z') + d} ≤ J`. -/
theorem Dset_le_Jset (n m : ℕ) (A : Finset ℤ) (d : Fin n → ℤ) : Dset n m A d ≤ Jset n m A := by
  classical
  set V := (tup m A).image (zpsum n)
  have hD : Dset n m A d = ∑ v ∈ V, fib n m A v * fib n m A (v - d) := by
    rw [Dset, card_eq_sum_card_fiberwise (f := fun p => zpsum n p.1) (t := V)
      fun p hp => mem_image_of_mem _ (mem_product.1 (mem_filter.1 hp).1).1]
    refine sum_congr rfl fun v _ => ?_
    rw [fib, fib, ← card_product]
    congr 1
    ext ⟨z, z'⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hz, hz'⟩, he⟩, rfl⟩
      exact ⟨⟨hz, rfl⟩, hz', by rw [he]; abel⟩
    · rintro ⟨⟨hz, rfl⟩, hz', he⟩
      exact ⟨⟨⟨hz, hz'⟩, by rw [he]; abel⟩, rfl⟩
  have hshift : ∑ v ∈ V, fib n m A (v - d) ^ 2 ≤ ∑ v ∈ V, fib n m A v ^ 2 := by
    have hsub : ∑ v ∈ V, fib n m A (v - d) ^ 2 =
        ∑ w ∈ V.image (· - d), fib n m A w ^ 2 :=
(sum_image (f := fun w => fib n m A w ^ 2) (g := fun x : Fin n → ℤ => x - d) (s := V)
        fun x _ y _ h => by simpa using h).symm
    rw [hsub]
    have hzero : ∀ w ∈ V.image (· - d), w ∉ V → fib n m A w ^ 2 = 0 := by
      intro w _ hw
      have : fib n m A w = 0 := by
        rw [fib, card_eq_zero, filter_eq_empty_iff]
        intro z hz hzw
        exact hw (hzw ▸ mem_image_of_mem _ hz)
      simp [this]
    calc ∑ w ∈ V.image (· - d), fib n m A w ^ 2
        = ∑ w ∈ (V.image (· - d)).filter (· ∈ V), fib n m A w ^ 2 := by
          rw [sum_filter_of_ne]
          intro w hw h0
          by_contra hwV
          exact h0 (hzero w hw hwV)
      _ ≤ ∑ w ∈ V, fib n m A w ^ 2 :=
          sum_le_sum_of_subset fun w hw => (mem_filter.1 hw).2
  rw [hD, Jset_eq_sum_fib]
  have h2 : ∀ v ∈ V, 2 * (fib n m A v * fib n m A (v - d)) ≤
      fib n m A v ^ 2 + fib n m A (v - d) ^ 2 := fun v _ => by
    nlinarith [sq_nonneg ((fib n m A v : ℤ) - fib n m A (v - d))]
  have := sum_le_sum h2
  rw [← mul_sum, sum_add_distrib] at this
  change _ ≤ ∑ v ∈ V, _
  omega

/-- **Splitting off `k` coordinates.** `J_{k+m}(A) ≤ #A^(2k) J_m(A)`. -/
theorem Jset_add_le (n k m : ℕ) (A : Finset ℤ) :
    Jset n (k + m) A ≤ #A ^ (2 * k) * Jset n m A := by
  classical
  set L : (Fin (k + m) → ℤ) → (Fin k → ℤ) := fun z i => z (Fin.castAdd m i)
  set R : (Fin (k + m) → ℤ) → (Fin m → ℤ) := fun z i => z (Fin.natAdd k i)
  have hsplit : ∀ z : Fin (k + m) → ℤ, zpsum n z = zpsum n (L z) + zpsum n (R z) := by
    intro z
    funext j
    simp only [zpsum, Pi.add_apply, Fin.sum_univ_add, L, R]
  have hL : ∀ z ∈ tup (k + m) A, L z ∈ tup k A := fun z hz =>
    Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hz _
  have hR : ∀ z ∈ tup (k + m) A, R z ∈ tup m A := fun z hz =>
    Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hz _
  have hLR : ∀ z w : Fin (k + m) → ℤ, L z = L w → R z = R w → z = w := by
    intro z w h1 h2
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrFun h1 i
    · exact congrFun h2 i
  rw [Jset, card_eq_sum_card_fiberwise (f := fun p => (L p.1, L p.2))
    (t := tup k A ×ˢ tup k A) fun p hp => by
      obtain ⟨⟨h1, h2⟩, _⟩ := mem_filter.1 hp |>.imp mem_product.1 id
      exact mem_product.2 ⟨hL _ h1, hL _ h2⟩]
  calc ∑ x ∈ tup k A ×ˢ tup k A, #{p ∈ {p ∈ tup (k + m) A ×ˢ tup (k + m) A |
        zpsum n p.1 = zpsum n p.2} | (L p.1, L p.2) = x}
      ≤ ∑ _x ∈ tup k A ×ˢ tup k A, Jset n m A := by
        refine sum_le_sum fun x _ => ?_
        refine le_trans ?_ (Dset_le_Jset n m A (zpsum n x.2 - zpsum n x.1))
        refine card_le_card_of_injOn (fun p => (R p.1, R p.2)) ?_ ?_
        · intro p hp
          simp only [mem_coe, mem_filter, mem_product] at hp
          obtain ⟨⟨⟨h1, h2⟩, he⟩, hx⟩ := hp
          simp only [mem_coe, mem_filter, mem_product]
          refine ⟨⟨hR _ h1, hR _ h2⟩, ?_⟩
          rw [hsplit, hsplit] at he
          rw [← hx]
          simp only at he ⊢
          rw [← sub_eq_zero] at he ⊢
          rw [← he]
          abel
        · intro p hp q hq hpq
          simp only [mem_coe, mem_filter, mem_product] at hp hq
          simp only [Prod.mk.injEq] at hpq
          have h1 : L p.1 = L q.1 := congrArg Prod.fst (hp.2.trans hq.2.symm)
          have h2 : L p.2 = L q.2 := congrArg Prod.snd (hp.2.trans hq.2.symm)
          exact Prod.ext (hLR _ _ h1 hpq.1) (hLR _ _ h2 hpq.2)
    _ = #A ^ (2 * k) * Jset n m A := by
        rw [sum_const, card_product, card_tup, smul_eq_mul]
        ring

/-- `Jset` on `[1, X] ⊆ ℤ` is `vinoJ`. -/
theorem Jset_Icc_eq_vinoJ (n k X : ℕ) : Jset n k (Icc 1 (X : ℤ)) = vinoJ n k X := by
  classical
  have hmem : ∀ z : Fin k → ℕ, z ∈ tuples k X ↔ (fun i => (z i : ℤ)) ∈ tup k (Icc 1 (X : ℤ)) := by
    intro z
    simp only [tuples, tup, Fintype.mem_piFinset, mem_Icc]
    exact forall_congr' fun i => by omega
  have hps : ∀ z z' : Fin k → ℕ, (zpsum n (fun i => (z i : ℤ)) = zpsum n (fun i => (z' i : ℤ)) ↔
      psum n z = psum n z') := by
    intro z z'
    constructor
    · intro h
      funext j
      have := congrFun h j
      simp only [zpsum] at this
      simp only [psum]
      exact_mod_cast this
    · intro h
      funext j
      have := congrFun h j
      simp only [psum] at this
      simp only [zpsum]
      exact_mod_cast this
  symm
  refine card_nbij (fun p => ((fun i => (p.1 i : ℤ)), (fun i => (p.2 i : ℤ)))) ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨(hmem _).1 hp.1.1, (hmem _).1 hp.1.2⟩, (hps _ _).2 hp.2⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (funext fun i => by exact_mod_cast congrFun h.1 i)
      (funext fun i => by exact_mod_cast congrFun h.2 i)
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, tup, Fintype.mem_piFinset,
      mem_Icc] at hq
    refine ⟨((fun i => (q.1 i).toNat), (fun i => (q.2 i).toNat)), ?_, ?_⟩
    · have e1 : (fun i => (((q.1 i).toNat : ℕ) : ℤ)) = q.1 :=
        funext fun i => Int.toNat_of_nonneg (by linarith [(hq.1.1 i).1])
      have e2 : (fun i => (((q.2 i).toNat : ℕ) : ℤ)) = q.2 :=
        funext fun i => Int.toNat_of_nonneg (by linarith [(hq.1.2 i).1])
      simp only [mem_coe, mem_filter, mem_product]
      refine ⟨⟨(hmem _).2 ?_, (hmem _).2 ?_⟩, (hps _ _).1 ?_⟩
      · rw [e1]; exact Fintype.mem_piFinset.2 fun i => mem_Icc.2 (hq.1.1 i)
      · rw [e2]; exact Fintype.mem_piFinset.2 fun i => mem_Icc.2 (hq.1.2 i)
      · rw [e1, e2]; exact hq.2
    · ext i
      · exact Int.toNat_of_nonneg (by linarith [(hq.1.1 i).1])
      · exact Int.toNat_of_nonneg (by linarith [(hq.1.2 i).1])

end CollatzPosDens.Level.KorobovProof
