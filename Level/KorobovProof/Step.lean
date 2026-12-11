module

public import Level.KorobovProof.Grid
public import Level.KorobovProof.Lifting

/-!
# F1: the residue split

Reconstruction §3, "One step", before simplification (§7 item F1). Fix a prime `p > n`, write
`A = [1, P]`, `h = n + m` with `m ≥ 1`, and `Y = ⌊P/p⌋ + 1`.

* `cls_subset_image`, `jset_cls_le`: each class of `A` modulo `p` is inside an affine image of
  `[1, Y]`, so its moments are at most those of `[1, Y]`.
* `card_fixed_le`, `card_good_le`: the nonsingular pairs (both sides contain `n` entries pairwise
  distinct modulo `p`) are covered by `h^n · h^n` position choices; each choice is moved to the
  front by a permutation, giving `nsCount`.
* `card_bad_le`: the singular pairs, by residue patterns and `pattern_le`.
* `nsCount_cls_le`: the class count with the distinguished entries fixed, by translation and the
  lifting lemma.
* `step_count`: `J_{n+m}(P) ≤ ((n+m)^(2n) p^(2m) P^n n! p^(n(n-1)/2) K^n
  + 2 C(p, n-1) (n-1)^(n+m) p^(n+m) Y^(2n)) · J_m(Y)`, with `K = ⌊(P-1)/p^n⌋ + 1`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

/-- The class of `[1, P]` at residue `c` modulo `p`. -/
def cls (P p : ℕ) (c : ℤ) : Finset ℤ := {x ∈ Icc 1 (P : ℤ) | x % (p : ℤ) = c}

theorem cls_subset_image (P p : ℕ) (hp : 0 < p) (c : ℤ) :
    cls P p c ⊆ (Icc 1 ((P / p + 1 : ℕ) : ℤ)).image fun u => (c - p) + p * u := by
  intro x hx
  simp only [cls, mem_filter, mem_Icc] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  refine mem_image.2 ⟨x / p + 1, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have := Int.ediv_nonneg (by linarith : (0 : ℤ) ≤ x) hp'.le
    linarith
  · have : x / p ≤ (P : ℤ) / p := Int.ediv_le_ediv hp' h2
    push_cast
    linarith
  · rw [Int.emod_def] at h3
    linear_combination -h3

theorem jset_cls_le (n k P p : ℕ) (hp : 0 < p) (c : ℤ) :
    Jset n k (cls P p c) ≤ vinoJ n k (P / p + 1) := by
  rw [← Jset_Icc_eq_vinoJ]
  exact (Jset_mono (cls_subset_image P p hp c)).trans
    (Jset_image_affine_le _ _ (by exact_mod_cast hp.ne') _)

theorem zpsum_comp_perm {n h : ℕ} (z : Fin h → ℤ) (σ : Equiv.Perm (Fin h)) :
    zpsum n (fun i => z (σ i)) = zpsum n z := by
  funext j
  exact Equiv.sum_comp σ (fun i => z i ^ (j.1 + 1))

theorem zpsum_split {n k m : ℕ} (z : Fin (k + m) → ℤ) :
    zpsum n z = zpsum n (fun i => z (Fin.castAdd m i)) + zpsum n (fun i => z (Fin.natAdd k i)) := by
  funext j
  simp only [zpsum, Pi.add_apply, Fin.sum_univ_add]

theorem exists_perm_castAdd {n m : ℕ} (ι : Fin n → Fin (n + m)) (hι : Function.Injective ι) :
    ∃ σ : Equiv.Perm (Fin (n + m)), ∀ i, σ (Fin.castAdd m i) = ι i := by
  classical
  let e : {x // x ∈ Set.range (Fin.castAdd m : Fin n → Fin (n + m))} ≃ {x // x ∈ Set.range ι} :=
    (Equiv.ofInjective _ (Fin.castAdd_injective _ _)).symm.trans (Equiv.ofInjective ι hι)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
  simp only [e, Equiv.trans_apply]
  rw [show (⟨Fin.castAdd m i, ⟨i, rfl⟩⟩ : Set.range (Fin.castAdd m : Fin n → Fin (n + m))) =
    Equiv.ofInjective _ (Fin.castAdd_injective _ _) i from rfl, Equiv.symm_apply_apply]
  rfl

/-- Tuples from `[1, P]` pairwise distinct modulo `p`. -/
def Dist (n P p : ℕ) : Finset (Fin n → ℤ) :=
  {x ∈ tup n (Icc 1 (P : ℤ)) | ∀ i l, i ≠ l → ¬ (p : ℤ) ∣ x i - x l}

theorem mem_Dist_Icc {n P p : ℕ} : ∀ x ∈ Dist n P p, ∀ i, x i ∈ Icc 1 (P : ℤ) :=
  fun _ hx i => Fintype.mem_piFinset.1 (mem_filter.1 hx).1 i

/-- **Fixed positions.** -/
theorem card_fixed_le {n m P p : ℕ} (ι ι' : Fin n → Fin (n + m)) :
    #{q ∈ tup (n + m) (Icc 1 (P : ℤ)) ×ˢ tup (n + m) (Icc 1 (P : ℤ)) |
      zpsum n q.1 = zpsum n q.2 ∧ (∀ i l, i ≠ l → ¬ (p : ℤ) ∣ q.1 (ι i) - q.1 (ι l)) ∧
        ∀ i l, i ≠ l → ¬ (p : ℤ) ∣ q.2 (ι' i) - q.2 (ι' l)} ≤
      nsCount n m (Dist n P p) (Icc 1 (P : ℤ)) := by
  classical
  by_cases hι : Function.Injective ι
  swap
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hι
    refine le_of_eq_of_le (card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => ?_)) (Nat.zero_le _)
    exact h.2.1 a b hne (by rw [hab, sub_self]; exact dvd_zero _)
  by_cases hι' : Function.Injective ι'
  swap
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hι'
    refine le_of_eq_of_le (card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => ?_)) (Nat.zero_le _)
    exact h.2.2 a b hne (by rw [hab, sub_self]; exact dvd_zero _)
  obtain ⟨σ, hσ⟩ := exists_perm_castAdd ι hι
  obtain ⟨σ', hσ'⟩ := exists_perm_castAdd ι' hι'
  refine card_le_card_of_injOn
    (fun q => (((fun i => q.1 (σ (Fin.castAdd m i))), (fun i => q.1 (σ (Fin.natAdd n i)))),
      ((fun i => q.2 (σ' (Fin.castAdd m i))), (fun i => q.2 (σ' (Fin.natAdd n i)))))) ?_ ?_
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨hq1, hq2⟩, heq, hd1, hd2⟩ := hq
    have e1 := zpsum_split (n := n) (fun i => q.1 (σ i))
    have e2 := zpsum_split (n := n) (fun i => q.2 (σ' i))
    rw [zpsum_comp_perm] at e1 e2
    simp only [Dist, coe_filter, mem_product, Set.mem_ofPred_eq, mem_filter]
    refine ⟨⟨⟨⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hq1 _, ?_⟩,
      Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hq1 _⟩,
      ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hq2 _, ?_⟩,
      Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hq2 _⟩, ?_⟩
    · intro i l hil
      simp only [hσ]
      exact hd1 i l hil
    · intro i l hil
      simp only [hσ']
      exact hd2 i l hil
    · rw [← e1, ← e2, heq]
  · intro q _ q' _ hqq
    simp only [Prod.mk.injEq] at hqq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hqq
    have k1 : ∀ x, q.1 (σ x) = q'.1 (σ x) := fun x =>
      Fin.addCases (fun i => congrFun h1 i) (fun i => congrFun h2 i) x
    have k2 : ∀ x, q.2 (σ' x) = q'.2 (σ' x) := fun x =>
      Fin.addCases (fun i => congrFun h3 i) (fun i => congrFun h4 i) x
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simpa using k1 (σ.symm x)
    · simpa using k2 (σ'.symm x)

/-- Some `n` entries are pairwise distinct modulo `p`. -/
def Good (n p : ℕ) {k : ℕ} (z : Fin k → ℤ) : Prop :=
  ∃ ι : Fin n → Fin k, ∀ i l, i ≠ l → ¬ (p : ℤ) ∣ z (ι i) - z (ι l)

instance {n p k : ℕ} (z : Fin k → ℤ) : Decidable (Good n p z) := by
  unfold Good
  infer_instance

theorem good_of_card {n p k : ℕ} {z : Fin k → ℤ}
    (h : n ≤ #(univ.image fun i => z i % (p : ℤ))) : Good n p z := by
  classical
  obtain ⟨T, hTR, hT⟩ := exists_subset_card_eq h
  let e : T ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hT)
  have hpre : ∀ i : Fin n, ∃ k, z k % (p : ℤ) = (e.symm i : ℤ) := fun i => by
    have := hTR (e.symm i).2
    simpa using this
  choose ι hι using hpre
  refine ⟨ι, fun i l hil hd => hil ?_⟩
  have hm : z (ι l) % (p : ℤ) = z (ι i) % (p : ℤ) := Int.modEq_iff_dvd.2 hd
  rw [hι, hι] at hm
  exact e.symm.injective (Subtype.ext hm.symm)

/-- **Nonsingular pairs.** -/
theorem card_good_le (n m P p : ℕ) :
    #{q ∈ tup (n + m) (Icc 1 (P : ℤ)) ×ˢ tup (n + m) (Icc 1 (P : ℤ)) |
      zpsum n q.1 = zpsum n q.2 ∧ Good n p q.1 ∧ Good n p q.2} ≤
      (n + m) ^ n * (n + m) ^ n * nsCount n m (Dist n P p) (Icc 1 (P : ℤ)) := by
  classical
  calc _ ≤ #((univ ×ˢ univ : Finset ((Fin n → Fin (n + m)) × (Fin n → Fin (n + m)))).biUnion
        fun ιι => {q ∈ tup (n + m) (Icc 1 (P : ℤ)) ×ˢ tup (n + m) (Icc 1 (P : ℤ)) |
          zpsum n q.1 = zpsum n q.2 ∧
            (∀ i l, i ≠ l → ¬ (p : ℤ) ∣ q.1 (ιι.1 i) - q.1 (ιι.1 l)) ∧
            ∀ i l, i ≠ l → ¬ (p : ℤ) ∣ q.2 (ιι.2 i) - q.2 (ιι.2 l)}) := by
        refine card_le_card fun q hq => ?_
        obtain ⟨hq0, heq, ⟨ι, hι⟩, ⟨ι', hι'⟩⟩ := mem_filter.1 hq
        exact mem_biUnion.2 ⟨(ι, ι'), mem_product.2 ⟨mem_univ _, mem_univ _⟩,
          mem_filter.2 ⟨hq0, heq, hι, hι'⟩⟩
    _ ≤ ∑ _ιι ∈ (univ ×ˢ univ : Finset ((Fin n → Fin (n + m)) × (Fin n → Fin (n + m)))),
          nsCount n m (Dist n P p) (Icc 1 (P : ℤ)) :=
        card_biUnion_le.trans (sum_le_sum fun ιι _ => card_fixed_le ιι.1 ιι.2)
    _ = _ := by
        rw [sum_const, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

/-- **Singular pairs.** -/
theorem card_bad_le {n m P p : ℕ} (hn : 1 ≤ n) (hp : 0 < p) (hnp : n ≤ p) :
    #{q ∈ tup (n + m) (Icc 1 (P : ℤ)) ×ˢ tup (n + m) (Icc 1 (P : ℤ)) |
      zpsum n q.1 = zpsum n q.2 ∧ ¬ Good n p q.1} ≤
      vinoJ n (n + m) (P / p + 1) * (p.choose (n - 1) * (n - 1) ^ (n + m) * p ^ (n + m)) := by
  classical
  set S := {q ∈ tup (n + m) (Icc 1 (P : ℤ)) ×ˢ tup (n + m) (Icc 1 (P : ℤ)) |
      zpsum n q.1 = zpsum n q.2 ∧ ¬ Good n p q.1}
  set π : (Fin (n + m) → ℤ) × (Fin (n + m) → ℤ) → (Fin (n + m) → ℤ) × (Fin (n + m) → ℤ) :=
    fun q => (fun i => q.1 i % (p : ℤ), fun i => q.2 i % (p : ℤ))
  set Bad : Finset (Fin (n + m) → ℤ) := (powersetCard (n - 1) (Ico (0 : ℤ) p)).biUnion
    fun T => Fintype.piFinset fun _ => T
  set All : Finset (Fin (n + m) → ℤ) := Fintype.piFinset fun _ => Ico (0 : ℤ) p
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hmodI : ∀ x : ℤ, x % (p : ℤ) ∈ Ico (0 : ℤ) p := fun x =>
    mem_Ico.2 ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩
  have himg : S.image π ⊆ Bad ×ˢ All := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨-, -, hbad⟩ := mem_filter.1 hq
    refine mem_product.2 ⟨?_, Fintype.mem_piFinset.2 fun i => hmodI _⟩
    set R := univ.image fun i => q.1 i % (p : ℤ)
    have hR : #R ≤ n - 1 := by
      by_contra hc
      exact hbad (good_of_card (show n ≤ #R by omega))
    have hRI : R ⊆ Ico (0 : ℤ) p := fun x hx => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact hmodI _
    obtain ⟨T, hRT, hTI, hT⟩ := exists_subsuperset_card_eq hRI hR (by simp; omega)
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨hTI, hT⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    exact hRT (mem_image.2 ⟨i, mem_univ _, rfl⟩)
  have hfib : ∀ r ∈ S.image π, #{q ∈ S | π q = r} ≤ vinoJ n (n + m) (P / p + 1) := by
    intro r _
    calc _ ≤ #{q ∈ Fintype.piFinset (fun i => cls P p (r.1 i)) ×ˢ
          Fintype.piFinset (fun i => cls P p (r.2 i)) | zpsum n q.1 = zpsum n q.2} := by
          refine card_le_card fun q hq => ?_
          obtain ⟨hqS, hqr⟩ := mem_filter.1 hq
          obtain ⟨hq0, heq, -⟩ := mem_filter.1 hqS
          obtain ⟨hq1, hq2⟩ := mem_product.1 hq0
          refine mem_filter.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
            Fintype.mem_piFinset.2 fun i => ?_⟩, heq⟩
          · exact mem_filter.2 ⟨Fintype.mem_piFinset.1 hq1 i, by rw [← hqr]⟩
          · exact mem_filter.2 ⟨Fintype.mem_piFinset.1 hq2 i, by rw [← hqr]⟩
      _ ≤ _ := pattern_le (by omega) _ _ (fun i => filter_subset _ _) (fun i => filter_subset _ _)
          (fun i => jset_cls_le n _ P p hp _) (fun i => jset_cls_le n _ P p hp _)
  calc #S ≤ vinoJ n (n + m) (P / p + 1) * #(S.image π) := card_le_mul_card_image _ _ hfib
    _ ≤ vinoJ n (n + m) (P / p + 1) * (#Bad * #All) := by
        rw [← card_product]
        exact Nat.mul_le_mul_left _ (card_le_card himg)
    _ ≤ vinoJ n (n + m) (P / p + 1) * (p.choose (n - 1) * (n - 1) ^ (n + m) * p ^ (n + m)) := by
        refine Nat.mul_le_mul_left _ ?_
        have hAll : #All = p ^ (n + m) := by simp [All]
        have hBad : #Bad ≤ p.choose (n - 1) * (n - 1) ^ (n + m) := by
          refine card_biUnion_le.trans (le_of_eq ?_)
          calc _ = ∑ _T ∈ powersetCard (n - 1) (Ico (0 : ℤ) p), (n - 1) ^ (n + m) := by
                refine sum_congr rfl fun T hT => ?_
                rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
                  (mem_powersetCard.1 hT).2]
            _ = p.choose (n - 1) * (n - 1) ^ (n + m) := by simp
        rw [hAll]
        exact Nat.mul_le_mul_right _ hBad

/-- The moment differences of two tuples whose completions by entries of one class agree. -/
theorem lift_of_solution {n m P p : ℕ} {c : ℤ} {x y : Fin n → ℤ} {u v : Fin m → ℤ}
    (hu : ∀ i, u i ∈ cls P p c) (hv : ∀ i, v i ∈ cls P p c)
    (heq : zpsum n x + zpsum n u = zpsum n y + zpsum n v) (j : Fin n) :
    (p : ℤ) ^ (j.1 + 1) ∣ zpsum n (fun i => x i - c) j - zpsum n (fun i => y i - c) j := by
  have hsplit : ∀ (a : Fin n → ℤ) (b : Fin m → ℤ),
      zpsum n (fun i => Fin.append a b i + -c) =
        zpsum n (fun i => a i - c) + zpsum n (fun i => b i - c) := by
    intro a b
    rw [zpsum_split]
    simp only [Fin.append_left, Fin.append_right, ← sub_eq_add_neg]
  have happ : ∀ (a : Fin n → ℤ) (b : Fin m → ℤ),
      zpsum n (Fin.append a b) = zpsum n a + zpsum n b := by
    intro a b
    rw [zpsum_split]
    simp only [Fin.append_left, Fin.append_right]
  have h1 : zpsum n (Fin.append x u) = zpsum n (Fin.append y v) := by rw [happ, happ, heq]
  have h2 := zpsum_add_const h1 (-c)
  rw [hsplit, hsplit] at h2
  have hcls : ∀ (b : Fin m → ℤ), (∀ i, b i ∈ cls P p c) →
      (p : ℤ) ^ (j.1 + 1) ∣ zpsum n (fun i => b i - c) j := by
    intro b hb
    refine dvd_sum fun i _ => pow_dvd_pow_of_dvd ?_ _
    have := (mem_filter.1 (hb i)).2
    rw [Int.emod_def] at this
    exact ⟨b i / p, by linear_combination this⟩
  have h3 := congrFun h2 j
  simp only [Pi.add_apply] at h3
  have := dvd_sub (hcls v hv) (hcls u hu)
  rwa [show zpsum n (fun i => v i - c) j - zpsum n (fun i => u i - c) j =
    zpsum n (fun i => x i - c) j - zpsum n (fun i => y i - c) j by linear_combination -h3] at this

/-- **Class count with the distinguished entries.** -/
theorem nsCount_cls_le {n m P p : ℕ} (hp : p.Prime) (hnp : n < p) (c : ℤ) :
    nsCount n m (Dist n P p) (cls P p c) ≤
      P ^ n * (n ! * (∏ j : Fin n, p ^ (n - (j.1 + 1))) *
        ((((P : ℤ) - 1) / (p : ℤ) ^ n + 1).toNat) ^ n) * vinoJ n m (P / p + 1) := by
  classical
  set K := (((P : ℤ) - 1) / (p : ℤ) ^ n + 1).toNat
  set L := n ! * (∏ j : Fin n, p ^ (n - (j.1 + 1))) * K ^ n
  set S := {q ∈ (Dist n P p ×ˢ tup m (cls P p c)) ×ˢ (Dist n P p ×ˢ tup m (cls P p c)) |
    zpsum n q.1.1 + zpsum n q.1.2 = zpsum n q.2.1 + zpsum n q.2.2}
  set f : ((Fin n → ℤ) × (Fin m → ℤ)) × ((Fin n → ℤ) × (Fin m → ℤ)) →
    (Fin n → ℤ) × (Fin n → ℤ) := fun q => (q.1.1, q.2.1)
  set LC := {xy ∈ Dist n P p ×ˢ Dist n P p | ∀ j : Fin n,
    (p : ℤ) ^ (j.1 + 1) ∣ zpsum n (fun i => xy.1 i - c) j - zpsum n (fun i => xy.2 i - c) j}
  have hfib : ∀ r ∈ S.image f, #{q ∈ S | f q = r} ≤ vinoJ n m (P / p + 1) := by
    intro r _
    calc _ ≤ Dset n m (cls P p c) (zpsum n r.2 - zpsum n r.1) := by
          refine card_le_card_of_injOn (fun q => (q.1.2, q.2.2)) ?_ ?_
          · intro q hq
            simp only [S, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hq
            obtain ⟨⟨⟨⟨-, hu⟩, -, hv⟩, heq⟩, hr⟩ := hq
            simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
            refine ⟨⟨hu, hv⟩, ?_⟩
            rw [← hr]
            simp only [f]
            linear_combination heq
          · intro q hq q' hq' hqq
            simp only [coe_filter, Set.mem_ofPred_eq] at hq hq'
            simp only [Prod.mk.injEq] at hqq
            have e1 : q.1.1 = q'.1.1 :=
              (congrArg Prod.fst hq.2).trans (congrArg Prod.fst hq'.2).symm
            have e2 : q.2.1 = q'.2.1 :=
              (congrArg Prod.snd hq.2).trans (congrArg Prod.snd hq'.2).symm
            exact Prod.ext (Prod.ext e1 hqq.1) (Prod.ext e2 hqq.2)
      _ ≤ Jset n m (cls P p c) := Dset_le_Jset _ _ _ _
      _ ≤ _ := jset_cls_le n m P p hp.pos c
  have himg : S.image f ⊆ LC := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨hq0, heq⟩ := mem_filter.1 hq
    obtain ⟨⟨hx, hu⟩, hy, hv⟩ := mem_product.1 hq0 |>.imp mem_product.1 mem_product.1
    exact mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, lift_of_solution
      (fun i => Fintype.mem_piFinset.1 hu i) (fun i => Fintype.mem_piFinset.1 hv i) heq⟩
  have hLC : #LC ≤ P ^ n * L := by
    have hfib2 : ∀ y ∈ LC.image Prod.snd, #{xy ∈ LC | xy.2 = y} ≤ L := by
      intro y _
      calc _ ≤ #{z ∈ tup n (Ico (1 - c) (1 - c + P)) | (∀ i k, i ≠ k → ¬ (p : ℤ) ∣ z i - z k) ∧
            ∀ j : Fin n, (p : ℤ) ^ (j.1 + 1) ∣ zpsum n z j - zpsum n (fun i => y i - c) j} := by
            refine card_le_card_of_injOn (fun xy i => xy.1 i - c) ?_ ?_
            · intro xy hxy
              simp only [coe_filter, Set.mem_ofPred_eq, LC, mem_filter, mem_product] at hxy
              obtain ⟨⟨⟨hx, -⟩, hlc⟩, rfl⟩ := hxy
              obtain ⟨hxI, hxd⟩ := mem_filter.1 hx
              simp only [coe_filter, Set.mem_ofPred_eq]
              refine ⟨Fintype.mem_piFinset.2 fun i => ?_, fun i k hik => ?_, hlc⟩
              · have := mem_Icc.1 (Fintype.mem_piFinset.1 hxI i)
                exact mem_Ico.2 ⟨by linarith, by linarith⟩
              · simpa using hxd i k hik
            · intro xy hxy xy' hxy' he
              simp only [coe_filter, Set.mem_ofPred_eq, LC, mem_filter] at hxy hxy'
              have e1 : xy.1 = xy'.1 := funext fun i => by
                have := congrFun he i
                simp only at this
                linarith
              exact Prod.ext e1 (hxy.2.trans hxy'.2.symm)
        _ ≤ L := card_lift_le hp hnp _ _ K fun e => card_class_Ico_le (1 - c) P
            (pow_pos (by exact_mod_cast hp.pos) n) e
    have hsnd : LC.image Prod.snd ⊆ tup n (Icc 1 (P : ℤ)) := by
      intro y hy
      obtain ⟨xy, hxy, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_product.1 (mem_filter.1 hxy).1).2).1
    calc #LC ≤ L * #(LC.image Prod.snd) := card_le_mul_card_image _ _ hfib2
      _ ≤ L * P ^ n := by
          refine Nat.mul_le_mul_left _ ((card_le_card hsnd).trans ?_)
          rw [card_tup, Int.card_Icc]
          simp
      _ = P ^ n * L := by ring
  calc nsCount n m (Dist n P p) (cls P p c) = #S := rfl
    _ ≤ vinoJ n m (P / p + 1) * #(S.image f) := card_le_mul_card_image _ _ hfib
    _ ≤ vinoJ n m (P / p + 1) * (P ^ n * L) :=
        Nat.mul_le_mul_left _ ((card_le_card himg).trans hLC)
    _ = _ := by ring

/-- **One step, before simplification.** -/
theorem step_count {n m P p : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p.Prime) (hnp : n < p) :
    vinoJ n (n + m) P ≤
      ((n + m) ^ (2 * n) * p ^ (2 * m) * P ^ n *
          (n ! * p ^ (n * (n - 1) / 2) * ((((P : ℤ) - 1) / (p : ℤ) ^ n + 1).toNat) ^ n) +
        2 * (p.choose (n - 1) * (n - 1) ^ (n + m) * p ^ (n + m)) * (P / p + 1) ^ (2 * n)) *
        vinoJ n m (P / p + 1) := by
  classical
  have hbad := card_bad_le (m := m) (P := P) hn hp.pos hnp.le
  have hgood := card_good_le n m P p
  have hns := nsCount_split (n := n) (P := P) hm hp.pos (Dist n P p) mem_Dist_Icc
    (Icc 1 (P : ℤ)) le_rfl
  have hsumc := sum_le_sum fun c (_ : c ∈ Ico (0 : ℤ) p) =>
    nsCount_cls_le (m := m) (P := P) hp hnp c
  rw [sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, smul_eq_mul, prod_pow_tri] at hsumc
  have hJY : vinoJ n (n + m) (P / p + 1) ≤ (P / p + 1) ^ (2 * n) * vinoJ n m (P / p + 1) := by
    rw [← Jset_Icc_eq_vinoJ, ← Jset_Icc_eq_vinoJ]
    have := Jset_add_le n n m (Icc 1 ((P / p + 1 : ℕ) : ℤ))
    rwa [Int.card_Icc, show (((P / p + 1 : ℕ) : ℤ) + 1 - 1).toNat = P / p + 1 by
      rw [add_sub_cancel_right, Int.toNat_natCast]] at this
  set A := Icc 1 (P : ℤ)
  set Y := P / p + 1
  set K := (((P : ℤ) - 1) / (p : ℤ) ^ n + 1).toNat
  set T := tup (n + m) A ×ˢ tup (n + m) A
  have hsplit : vinoJ n (n + m) P ≤
      #{q ∈ T | zpsum n q.1 = zpsum n q.2 ∧ Good n p q.1 ∧ Good n p q.2} +
        #{q ∈ T | zpsum n q.1 = zpsum n q.2 ∧ ¬ Good n p q.1} +
        #{q ∈ T | zpsum n q.1 = zpsum n q.2 ∧ ¬ Good n p q.2} := by
    rw [← Jset_Icc_eq_vinoJ, Jset]
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    intro q hq
    obtain ⟨hqT, heq⟩ := mem_filter.1 hq
    by_cases h1 : Good n p q.1
    · by_cases h2 : Good n p q.2
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hqT, heq, h1, h2⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hqT, heq, h2⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hqT, heq, h1⟩))
  have hswap : #{q ∈ T | zpsum n q.1 = zpsum n q.2 ∧ ¬ Good n p q.2} =
      #{q ∈ T | zpsum n q.1 = zpsum n q.2 ∧ ¬ Good n p q.1} := by
    refine card_nbij Prod.swap ?_ Prod.swap_injective.injOn ?_
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq, T, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, hq.2.2⟩
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq, T, mem_product] at hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [coe_filter, Set.mem_ofPred_eq, T, mem_product, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, hq.2.2⟩
  have hp2 : p ^ (2 * m) = p ^ (2 * m - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  calc vinoJ n (n + m) P
      ≤ (n + m) ^ n * (n + m) ^ n * nsCount n m (Dist n P p) A +
          2 * (vinoJ n (n + m) Y * (p.choose (n - 1) * (n - 1) ^ (n + m) * p ^ (n + m))) := by
        rw [hswap] at hsplit
        omega
    _ ≤ (n + m) ^ n * (n + m) ^ n * (p ^ (2 * m - 1) *
            (p * (P ^ n * (n ! * p ^ (n * (n - 1) / 2) * K ^ n) * vinoJ n m Y))) +
          2 * (Y ^ (2 * n) * vinoJ n m Y *
            (p.choose (n - 1) * (n - 1) ^ (n + m) * p ^ (n + m))) := by
        gcongr
        all_goals first | exact hJY | exact hns.trans (Nat.mul_le_mul_left _ hsumc)
    _ = _ := by
        rw [hp2, show 2 * n = n + n by ring, pow_add]
        ring

end CollatzPosDens.Level.KorobovProof
