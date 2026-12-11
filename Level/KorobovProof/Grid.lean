module

public import Level.KorobovProof.Moment
public import Level.KorobovProof.Holder
public import Level.KorobovProof.Counts
public import Mathlib.Analysis.MeanInequalities

/-!
# F0: grid Parseval for weighted class sums

Reconstruction §3, "Orthogonality", and §7 item F1, last sentence: every torus integral of an
expanded product is replaced by the mean over a grid with moduli larger than every coordinate
frequency.

* `grid_parseval`: for finite index sets `U, V` with moment maps `φ, ψ` whose coordinate differences
  are below the moduli, `∑_c (∑_U e(c·φ/M)) conj(∑_V e(c·ψ/M)) = (∏ M) #{φ u = ψ v}`.
* `sum_piFinset_gph`: the sum over a product of sets factors into one-variable sums `T1`.
* `jset_grid`: the moment identity `(∏ M) J_h(B) = ∑_c |T1 B|^(2h)` for any `B ⊆ [1, P]`.
* `pattern_le`: for sets `B_i, B'_i ⊆ [1, P]` with `J_h(B_i), J_h(B'_i) ≤ V`, the count of
  `(z, w) ∈ ∏ B_i × ∏ B'_i` with equal moments is at most `V` (Hölder through AM-GM).
* `nsCount_split`: with distinguished tuples from `D` and `m ≥ 1` free entries,
  `N(A) ≤ p^(2m-1) ∑_c N(A_c)` over the classes `A_c` of `A` modulo `p`.
-/

@[expose] public section

open Finset ComplexConjugate

namespace CollatzPosDens.Level.KorobovProof

/-- The grid `∏_j [0, M_j)`. -/
def grid {n : ℕ} (M : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun j => range (M j)

/-- The phase of an integer moment vector at grid point `c`. -/
noncomputable def gph {n : ℕ} (M c : Fin n → ℕ) (v : Fin n → ℤ) : ℂ :=
  ex (∑ j, (c j : ℝ) * (v j : ℝ) / M j)

theorem gph_zero {n : ℕ} (M c : Fin n → ℕ) : gph M c 0 = 1 := by simp [gph, ex_zero]

theorem gph_add {n : ℕ} (M c : Fin n → ℕ) (v w : Fin n → ℤ) :
    gph M c (v + w) = gph M c v * gph M c w := by
  rw [gph, gph, gph, ← ex_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  push_cast
  ring

theorem gph_sum {n : ℕ} (M c : Fin n → ℕ) {ι : Type*} (s : Finset ι) (v : ι → Fin n → ℤ) :
    gph M c (∑ i ∈ s, v i) = ∏ i ∈ s, gph M c (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gph_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, gph_add, ih]

theorem gph_mul_conj {n : ℕ} (M c : Fin n → ℕ) (v w : Fin n → ℤ) :
    gph M c v * conj (gph M c w) = ∏ j, ex ((c j : ℝ) * ((v j - w j : ℤ) : ℝ) / M j) := by
  rw [gph, gph, ← ex_neg, ← ex_add, ← ex_sum]
  congr 1
  rw [← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **Grid Parseval.** -/
theorem grid_parseval {n : ℕ} {α β : Type*} (M : Fin n → ℕ) (hM : ∀ j, 0 < M j)
    (U : Finset α) (V : Finset β) (φ : α → Fin n → ℤ) (ψ : β → Fin n → ℤ)
    (hb : ∀ u ∈ U, ∀ v ∈ V, ∀ j, |φ u j - ψ v j| < M j) :
    ∑ c ∈ grid M, (∑ u ∈ U, gph M c (φ u)) * conj (∑ v ∈ V, gph M c (ψ v)) =
      (∏ j, (M j : ℂ)) * #{q ∈ U ×ˢ V | φ q.1 = ψ q.2} := by
  classical
  calc _ = ∑ c ∈ grid M, ∑ u ∈ U, ∑ v ∈ V,
        ∏ j, ex ((c j : ℝ) * ((φ u j - ψ v j : ℤ) : ℝ) / M j) := by
        refine sum_congr rfl fun c _ => ?_
        rw [map_sum, sum_mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => gph_mul_conj M c _ _
    _ = ∑ u ∈ U, ∑ v ∈ V, ∑ c ∈ grid M,
        ∏ j, ex ((c j : ℝ) * ((φ u j - ψ v j : ℤ) : ℝ) / M j) := by
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
    _ = ∑ u ∈ U, ∑ v ∈ V, if φ u = ψ v then ∏ j, (M j : ℂ) else 0 := by
        refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
        rw [grid, sum_grid_ex M hM (fun j => φ u j - ψ v j)]
        refine if_congr ⟨fun h => funext fun j => ?_, fun h j => ?_⟩ rfl rfl
        · exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (h j) (hb u hu v hv j))
        · simp [h]
    _ = _ := by
        rw [← sum_product' (f := fun u v => if φ u = ψ v then ∏ j, (M j : ℂ) else 0),
          ← sum_filter, sum_const, nsmul_eq_mul]
        ring

/-- One-variable class sum. -/
noncomputable def T1 {n : ℕ} (M c : Fin n → ℕ) (B : Finset ℤ) : ℂ :=
  ∑ x ∈ B, gph M c (fun j => x ^ (j.1 + 1))

theorem sum_piFinset_gph {n m : ℕ} (M c : Fin n → ℕ) (B : Fin m → Finset ℤ) :
    ∑ z ∈ Fintype.piFinset B, gph M c (zpsum n z) = ∏ i, T1 M c (B i) := by
  simp only [T1]
  rw [prod_univ_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← gph_sum]
  congr 1
  funext j
  simp [zpsum, Finset.sum_apply]

theorem sum_tup_gph {n m : ℕ} (M c : Fin n → ℕ) (B : Finset ℤ) :
    ∑ z ∈ tup m B, gph M c (zpsum n z) = T1 M c B ^ m := by
  rw [tup, sum_piFinset_gph, prod_const, card_univ, Fintype.card_fin]

theorem zpsum_bounds {n m P : ℕ} {z : Fin m → ℤ} (hz : ∀ i, z i ∈ Icc 1 (P : ℤ)) (j : Fin n) :
    0 ≤ zpsum n z j ∧ zpsum n z j ≤ m * (P : ℤ) ^ (j.1 + 1) := by
  constructor
  · exact sum_nonneg fun i _ => pow_nonneg (by linarith [(mem_Icc.1 (hz i)).1]) _
  · calc zpsum n z j ≤ ∑ _i : Fin m, (P : ℤ) ^ (j.1 + 1) :=
          sum_le_sum fun i _ =>
            pow_le_pow_left₀ (by linarith [(mem_Icc.1 (hz i)).1]) (mem_Icc.1 (hz i)).2 _
      _ = _ := by simp

theorem abs_sub_lt_of_bounds {a b B : ℤ} (ha : 0 ≤ a ∧ a ≤ B) (hb : 0 ≤ b ∧ b ≤ B) :
    |a - b| < B + 1 :=
  abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

/-- The standard moduli for length-`h` tuples from `[1, P]`. -/
def gridM (h P n : ℕ) : Fin n → ℕ := fun j => h * P ^ (j.1 + 1) + 1

theorem gridM_pos (h P n : ℕ) (j : Fin n) : 0 < gridM h P n j := Nat.succ_pos _

theorem prod_gridM_pos (h P n : ℕ) : 0 < ∏ j, (gridM h P n j : ℝ) :=
  prod_pos fun j _ => by exact_mod_cast gridM_pos h P n j

theorem mem_tup_Icc {m P : ℕ} {B : Finset ℤ} (hB : B ⊆ Icc 1 (P : ℤ)) {z : Fin m → ℤ}
    (hz : z ∈ tup m B) : ∀ i, z i ∈ Icc 1 (P : ℤ) :=
  fun i => hB (Fintype.mem_piFinset.1 hz i)

theorem mul_conj_pow_eq {z : ℂ} (h : ℕ) : z ^ h * conj (z ^ h) = ((‖z‖ ^ (2 * h) : ℝ) : ℂ) := by
  rw [Complex.mul_conj', norm_pow]
  push_cast
  ring

/-- **Moment identity on a set.** -/
theorem jset_grid {n h P : ℕ} (B : Finset ℤ) (hB : B ⊆ Icc 1 (P : ℤ)) :
    (∏ j, (gridM h P n j : ℝ)) * Jset n h B =
      ∑ c ∈ grid (gridM h P n), ‖T1 (gridM h P n) c B‖ ^ (2 * h) := by
  have hp := grid_parseval (gridM h P n) (gridM_pos h P n) (tup h B) (tup h B) (zpsum n)
    (zpsum n) fun u hu v hv j => by
      simp only [gridM]
      push_cast
      exact abs_sub_lt_of_bounds (zpsum_bounds (mem_tup_Icc hB hu) j)
        (zpsum_bounds (mem_tup_Icc hB hv) j)
  simp only [sum_tup_gph, mul_conj_pow_eq] at hp
  apply Complex.ofReal_injective
  push_cast
  rw [Jset, ← hp]
  simp only [Complex.ofReal_pow]

/-- **Pattern bound** (Hölder through AM-GM). -/
theorem pattern_le {n h P : ℕ} (hh : 1 ≤ h) (B B' : Fin h → Finset ℤ)
    (hB : ∀ i, B i ⊆ Icc 1 (P : ℤ)) (hB' : ∀ i, B' i ⊆ Icc 1 (P : ℤ)) {V : ℕ}
    (hV : ∀ i, Jset n h (B i) ≤ V) (hV' : ∀ i, Jset n h (B' i) ≤ V) :
    #{q ∈ Fintype.piFinset B ×ˢ Fintype.piFinset B' | zpsum n q.1 = zpsum n q.2} ≤ V := by
  classical
  set M := gridM h P n
  set Mp : ℝ := ∏ j, (M j : ℝ)
  have hMp : 0 < Mp := prod_gridM_pos h P n
  have hpars := grid_parseval M (gridM_pos h P n) (Fintype.piFinset B) (Fintype.piFinset B')
    (zpsum n) (zpsum n) fun u hu v hv j => by
      simp only [M, gridM]
      push_cast
      exact abs_sub_lt_of_bounds
        (zpsum_bounds (fun i => hB i (Fintype.mem_piFinset.1 hu i)) j)
        (zpsum_bounds (fun i => hB' i (Fintype.mem_piFinset.1 hv i)) j)
  simp only [sum_piFinset_gph] at hpars
  set a : Fin h ⊕ Fin h → (Fin n → ℕ) → ℝ := fun s c =>
    Sum.elim (fun i => ‖T1 M c (B i)‖) (fun i => ‖T1 M c (B' i)‖) s
  have ha0 : ∀ s c, 0 ≤ a s c := fun s c => by cases s <;> simp [a]
  have hJ : ∀ s, ∑ c ∈ grid M, a s c ^ (2 * h) ≤ Mp * V := by
    intro s
    cases s with
    | inl i =>
      simp only [a, Sum.elim_inl]
      rw [← jset_grid (B i) (hB i)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hV i) hMp.le
    | inr i =>
      simp only [a, Sum.elim_inr]
      rw [← jset_grid (B' i) (hB' i)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hV' i) hMp.le
  set w : ℝ := ((2 * h : ℕ) : ℝ)⁻¹
  have hcard : (#(univ : Finset (Fin h ⊕ Fin h)) : ℝ) = (2 * h : ℕ) := by
    rw [card_univ, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have h2h : ((2 * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hamgm : ∀ c, ∏ s, a s c ≤ ∑ s, w * a s c ^ (2 * h) := by
    intro c
    have := Real.geom_mean_le_arith_mean_weighted univ (fun _ => w) (fun s => a s c ^ (2 * h))
      (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, hcard]; exact mul_inv_cancel₀ h2h)
      (fun s _ => pow_nonneg (ha0 s c) _)
    simpa only [w, Real.pow_rpow_inv_natCast (ha0 _ c) (by omega : 2 * h ≠ 0)] using this
  have hcount : Mp * #{q ∈ Fintype.piFinset B ×ˢ Fintype.piFinset B' | zpsum n q.1 = zpsum n q.2}
      ≤ ∑ c ∈ grid M, ∏ s, a s c := by
    have hn := congrArg (‖·‖) hpars
    rw [norm_mul, norm_prod] at hn
    simp only [Complex.norm_natCast] at hn
    rw [← hn]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_mul, RCLike.norm_conj, norm_prod, norm_prod, Fintype.prod_sum_type]
    exact le_rfl
  have : Mp * #{q ∈ Fintype.piFinset B ×ˢ Fintype.piFinset B' | zpsum n q.1 = zpsum n q.2}
      ≤ Mp * V := by
    calc _ ≤ ∑ c ∈ grid M, ∏ s, a s c := hcount
      _ ≤ ∑ c ∈ grid M, ∑ s, w * a s c ^ (2 * h) := sum_le_sum fun c _ => hamgm c
      _ = ∑ s, w * ∑ c ∈ grid M, a s c ^ (2 * h) := by
          rw [sum_comm]
          exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm
      _ ≤ ∑ _s : Fin h ⊕ Fin h, w * (Mp * V) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hJ s) (by positivity)
      _ = Mp * V := by
          rw [sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
            show ((2 * h : ℕ) : ℝ) * w = 1 from mul_inv_cancel₀ h2h, one_mul]
  exact_mod_cast le_of_mul_le_mul_left this hMp

/-- Distinguished tuples from `D` followed by `m` free entries from `B`, on both sides. -/
def nsCount (n m : ℕ) (D : Finset (Fin n → ℤ)) (B : Finset ℤ) : ℕ :=
  #{q ∈ (D ×ˢ tup m B) ×ˢ (D ×ˢ tup m B) |
    zpsum n q.1.1 + zpsum n q.1.2 = zpsum n q.2.1 + zpsum n q.2.2}

/-- The phase sum of the distinguished tuples. -/
noncomputable def Gsum {n : ℕ} (M c : Fin n → ℕ) (D : Finset (Fin n → ℤ)) : ℂ :=
  ∑ x ∈ D, gph M c (zpsum n x)

theorem nsCount_grid {n m P : ℕ} (D : Finset (Fin n → ℤ))
    (hD : ∀ x ∈ D, ∀ i, x i ∈ Icc 1 (P : ℤ)) (B : Finset ℤ) (hB : B ⊆ Icc 1 (P : ℤ)) :
    (∏ j, (gridM (n + m) P n j : ℝ)) * nsCount n m D B =
      ∑ c ∈ grid (gridM (n + m) P n),
        ‖Gsum (gridM (n + m) P n) c D‖ ^ 2 * ‖T1 (gridM (n + m) P n) c B‖ ^ (2 * m) := by
  set M := gridM (n + m) P n
  have hb : ∀ q ∈ D ×ˢ tup m B, ∀ j, 0 ≤ zpsum n q.1 j + zpsum n q.2 j ∧
      zpsum n q.1 j + zpsum n q.2 j ≤ ((n + m : ℕ) : ℤ) * (P : ℤ) ^ (j.1 + 1) := by
    intro q hq j
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    have b1 := zpsum_bounds (hD _ h1) j
    have b2 := zpsum_bounds (mem_tup_Icc hB h2) j
    push_cast
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
  have hp := grid_parseval M (gridM_pos _ P n) (D ×ˢ tup m B) (D ×ˢ tup m B)
    (fun q => zpsum n q.1 + zpsum n q.2) (fun q => zpsum n q.1 + zpsum n q.2)
    fun u hu v hv j => by
      simp only [M, gridM, Pi.add_apply]
      push_cast
      have := abs_sub_lt_of_bounds (hb u hu j) (hb v hv j)
      push_cast at this
      exact this
  have hfac : ∀ c, ∑ q ∈ D ×ˢ tup m B, gph M c (zpsum n q.1 + zpsum n q.2) =
      Gsum M c D * T1 M c B ^ m := by
    intro c
    rw [sum_product, Gsum, ← sum_tup_gph, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => gph_add M c _ _
  simp only [hfac] at hp
  apply Complex.ofReal_injective
  push_cast
  rw [nsCount, ← hp]
  refine sum_congr rfl fun c _ => ?_
  rw [map_mul, mul_mul_mul_comm, mul_conj_pow_eq, Complex.mul_conj']
  push_cast
  ring

/-- **Class power mean.** -/
theorem nsCount_split {n m P p : ℕ} (hm : 1 ≤ m) (hp : 0 < p) (D : Finset (Fin n → ℤ))
    (hD : ∀ x ∈ D, ∀ i, x i ∈ Icc 1 (P : ℤ)) (A : Finset ℤ) (hA : A ⊆ Icc 1 (P : ℤ)) :
    nsCount n m D A ≤
      p ^ (2 * m - 1) * ∑ c ∈ Ico (0 : ℤ) p, nsCount n m D {x ∈ A | x % (p : ℤ) = c} := by
  classical
  set M := gridM (n + m) P n
  set Mp : ℝ := ∏ j, (M j : ℝ)
  have hMp : 0 < Mp := prod_gridM_pos _ P n
  have hcls : ∀ c, {x ∈ A | x % (p : ℤ) = c} ⊆ Icc 1 (P : ℤ) :=
    fun c => (filter_subset _ _).trans hA
  have hsplit : ∀ c', T1 M c' A = ∑ c ∈ Ico (0 : ℤ) p, T1 M c' {x ∈ A | x % (p : ℤ) = c} := by
    intro c'
    simp only [T1]
    rw [sum_fiberwise_of_maps_to (g := fun x : ℤ => x % (p : ℤ)) fun x _ => mem_Ico.2
      ⟨Int.emod_nonneg _ (by exact_mod_cast hp.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hp)⟩]
  have hcardI : (#(Ico (0 : ℤ) p) : ℝ) = p := by simp
  have hpow : ∀ c', ‖T1 M c' A‖ ^ (2 * m) ≤
      (p : ℝ) ^ (2 * m - 1) *
        ∑ c ∈ Ico (0 : ℤ) p, ‖T1 M c' {x ∈ A | x % (p : ℤ) = c}‖ ^ (2 * m) := by
    intro c'
    rw [← hcardI, hsplit]
    calc _ ≤ (∑ c ∈ Ico (0 : ℤ) p, ‖T1 M c' {x ∈ A | x % (p : ℤ) = c}‖) ^ (2 * m) :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := pow_sum_le' _ (fun _ _ => norm_nonneg _) (by omega)
  have key : Mp * nsCount n m D A ≤
      Mp * ((p : ℝ) ^ (2 * m - 1) *
        ∑ c ∈ Ico (0 : ℤ) p, nsCount n m D {x ∈ A | x % (p : ℤ) = c}) := by
    rw [nsCount_grid D hD A hA]
    calc _ ≤ ∑ c' ∈ grid M, ‖Gsum M c' D‖ ^ 2 * ((p : ℝ) ^ (2 * m - 1) *
          ∑ c ∈ Ico (0 : ℤ) p, ‖T1 M c' {x ∈ A | x % (p : ℤ) = c}‖ ^ (2 * m)) :=
          sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (hpow c') (by positivity)
      _ = (p : ℝ) ^ (2 * m - 1) * ∑ c ∈ Ico (0 : ℤ) p, ∑ c' ∈ grid M,
          ‖Gsum M c' D‖ ^ 2 * ‖T1 M c' {x ∈ A | x % (p : ℤ) = c}‖ ^ (2 * m) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by ring
      _ = (p : ℝ) ^ (2 * m - 1) * ∑ c ∈ Ico (0 : ℤ) p,
          Mp * (nsCount n m D {x ∈ A | x % (p : ℤ) = c} : ℝ) := by
          congr 1
          exact sum_congr rfl fun c _ => (nsCount_grid D hD _ (hcls c)).symm
      _ = _ := by
          push_cast
          simp only [mul_sum]
          exact sum_congr rfl fun c _ => by ring
  have := le_of_mul_le_mul_left key hMp
  exact_mod_cast this

end CollatzPosDens.Level.KorobovProof
