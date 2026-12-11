module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# `ℓ²` operator bounds for finite kernels

Blueprint milestone B, second layer: the bookkeeping that turns one-axis estimates into a bound for
the coordinatewise product.

* `OpBound V W K B`: `∑_{v ∈ V} ‖∑_{w ∈ W} K v w f w‖² ≤ B² ∑_{w ∈ W} ‖f w‖²` for every `f`.
* `OpBound.trivial`: kernels of modulus `≤ 1` have `OpBound` with any `B² ≥ #V #W`.
* `OpBound.min`, `OpBound.mono`, `OpBound.congr`, `OpBound.of_bij` (reindexing).
* `OpBound.bilinear`: `‖∑_v g v ∑_w K v w f w‖² ≤ B² ‖g‖² ‖f‖²` (Cauchy–Schwarz).
* `OpBound.prod`: the tensor product kernel on `V₁ × V₂` has constant `B₁ B₂` (apply the first
  estimate to slices, then sum squares over the other index).
* `OpBound.pi`: the same over `Fin n` coordinates, kernel `∏_j K j (v j) (w j)` on
  `piFinset I × piFinset J`, constant `∏_j B j`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.KorobovProof

/-- `‖∑_{i∈s} f i‖² ≤ #s ∑_{i∈s} ‖f i‖²`. -/
theorem norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ #s * ∑ i ∈ s, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- The kernel `K` maps `ℓ²(W)` to `ℓ²(V)` with norm at most `|B|`. -/
def OpBound {α β : Type*} (V : Finset α) (W : Finset β) (K : α → β → ℂ) (B : ℝ) : Prop :=
  ∀ f : β → ℂ, ∑ v ∈ V, ‖∑ w ∈ W, K v w * f w‖ ^ 2 ≤ B ^ 2 * ∑ w ∈ W, ‖f w‖ ^ 2

variable {α β α' β' : Type*} {V : Finset α} {W : Finset β} {K : α → β → ℂ} {B : ℝ}

theorem OpBound.trivial (hK : ∀ v w, ‖K v w‖ ≤ 1) (hB : (#V : ℝ) * #W ≤ B ^ 2) :
    OpBound V W K B := by
  intro f
  calc ∑ v ∈ V, ‖∑ w ∈ W, K v w * f w‖ ^ 2 ≤ ∑ _v ∈ V, (#W : ℝ) * ∑ w ∈ W, ‖f w‖ ^ 2 := by
        refine sum_le_sum fun v _ => (norm_sum_sq_le _ _).trans ?_
        gcongr with w
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hK v w)
    _ = (#V * #W) * ∑ w ∈ W, ‖f w‖ ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ B ^ 2 * ∑ w ∈ W, ‖f w‖ ^ 2 := by gcongr

theorem OpBound.mono (h : OpBound V W K B) (h0 : 0 ≤ B) {B' : ℝ} (hB : B ≤ B') :
    OpBound V W K B' :=
  fun f => (h f).trans (by gcongr)

theorem OpBound.min {B' : ℝ} (h : OpBound V W K B) (h' : OpBound V W K B') :
    OpBound V W K (min B B') := by
  rcases min_choice B B' with hm | hm <;> rw [hm]
  exacts [h, h']

theorem OpBound.congr {K' : α → β → ℂ} (h : OpBound V W K B)
    (hK : ∀ v ∈ V, ∀ w ∈ W, K v w = K' v w) : OpBound V W K' B := by
  intro f
  refine le_of_eq_of_le ?_ (h f)
  refine sum_congr rfl fun v hv => ?_
  rw [sum_congr rfl fun w hw => by rw [← hK v hv w hw]]

/-- Reindexing both sides by bijections. -/
theorem OpBound.of_bij {V' : Finset α'} {W' : Finset β'} (h : OpBound V W K B)
    (p : α' → α) (p' : α → α') (hp : ∀ v ∈ V', p v ∈ V) (hp' : ∀ v ∈ V, p' v ∈ V')
    (hpl : ∀ v ∈ V', p' (p v) = v) (hpr : ∀ v ∈ V, p (p' v) = v)
    (q : β' → β) (q' : β → β') (hq : ∀ w ∈ W', q w ∈ W) (hq' : ∀ w ∈ W, q' w ∈ W')
    (hql : ∀ w ∈ W', q' (q w) = w) (hqr : ∀ w ∈ W, q (q' w) = w) :
    OpBound V' W' (fun v w => K (p v) (q w)) B := by
  intro f
  have hW : ∀ v, ∑ w ∈ W', K v (q w) * f w = ∑ w ∈ W, K v w * f (q' w) := fun v =>
    sum_nbij' q q' hq hq' hql hqr fun w hw => by rw [hql w hw]
  have hf : ∑ w ∈ W', ‖f w‖ ^ 2 = ∑ w ∈ W, ‖f (q' w)‖ ^ 2 :=
    sum_nbij' q q' hq hq' hql hqr fun w hw => by rw [hql w hw]
  calc ∑ v ∈ V', ‖∑ w ∈ W', K (p v) (q w) * f w‖ ^ 2
      = ∑ v ∈ V, ‖∑ w ∈ W, K v w * f (q' w)‖ ^ 2 :=
        sum_nbij' p p' hp hp' hpl hpr fun v _ => by rw [hW]
    _ ≤ B ^ 2 * ∑ w ∈ W, ‖f (q' w)‖ ^ 2 := h _
    _ = B ^ 2 * ∑ w ∈ W', ‖f w‖ ^ 2 := by rw [hf]

/-- **Bilinear form.** Cauchy–Schwarz and the operator bound. -/
theorem OpBound.bilinear (h : OpBound V W K B) (g : α → ℂ) (f : β → ℂ) :
    ‖∑ v ∈ V, g v * ∑ w ∈ W, K v w * f w‖ ^ 2 ≤
      B ^ 2 * (∑ v ∈ V, ‖g v‖ ^ 2) * ∑ w ∈ W, ‖f w‖ ^ 2 := by
  calc ‖∑ v ∈ V, g v * ∑ w ∈ W, K v w * f w‖ ^ 2
      ≤ (∑ v ∈ V, ‖g v‖ * ‖∑ w ∈ W, K v w * f w‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ (∑ v ∈ V, ‖g v‖ ^ 2) * ∑ v ∈ V, ‖∑ w ∈ W, K v w * f w‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ v ∈ V, ‖g v‖ ^ 2) * (B ^ 2 * ∑ w ∈ W, ‖f w‖ ^ 2) := by
        gcongr
        exact h f
    _ = _ := by ring

/-- **Tensor product.** -/
theorem OpBound.prod {γ δ : Type*} {V₂ : Finset γ} {W₂ : Finset δ} {K₂ : γ → δ → ℂ} {B₂ : ℝ}
    (h₁ : OpBound V W K B) (h₂ : OpBound V₂ W₂ K₂ B₂) :
    OpBound (V ×ˢ V₂) (W ×ˢ W₂) (fun v w => K v.1 w.1 * K₂ v.2 w.2) (B * B₂) := by
  intro f
  set γf : β → γ → ℂ := fun w₁ v₂ => ∑ w₂ ∈ W₂, K₂ v₂ w₂ * f (w₁, w₂)
  have e1 : ∀ v₁ v₂, ∑ w ∈ W ×ˢ W₂, K v₁ w.1 * K₂ v₂ w.2 * f w =
      ∑ w₁ ∈ W, K v₁ w₁ * γf w₁ v₂ := by
    intro v₁ v₂
    rw [sum_product]
    refine sum_congr rfl fun w₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w₂ _ => ?_
    ring
  calc ∑ v ∈ V ×ˢ V₂, ‖∑ w ∈ W ×ˢ W₂, K v.1 w.1 * K₂ v.2 w.2 * f w‖ ^ 2
      = ∑ v₂ ∈ V₂, ∑ v₁ ∈ V, ‖∑ w₁ ∈ W, K v₁ w₁ * γf w₁ v₂‖ ^ 2 := by
        rw [sum_product_right]
        simp only [e1]
    _ ≤ ∑ v₂ ∈ V₂, B ^ 2 * ∑ w₁ ∈ W, ‖γf w₁ v₂‖ ^ 2 :=
        sum_le_sum fun v₂ _ => h₁ fun w₁ => γf w₁ v₂
    _ = B ^ 2 * ∑ w₁ ∈ W, ∑ v₂ ∈ V₂, ‖∑ w₂ ∈ W₂, K₂ v₂ w₂ * f (w₁, w₂)‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ B ^ 2 * ∑ w₁ ∈ W, B₂ ^ 2 * ∑ w₂ ∈ W₂, ‖f (w₁, w₂)‖ ^ 2 := by
        gcongr with w₁
        exact h₂ fun w₂ => f (w₁, w₂)
    _ = (B * B₂) ^ 2 * ∑ w ∈ W ×ˢ W₂, ‖f w‖ ^ 2 := by
        rw [sum_product, ← mul_sum, mul_pow]
        ring

/-- **Coordinatewise product.** For kernels `K j` with `OpBound (I j) (J j) (K j) (B j)`, the
product kernel on the boxes `piFinset I`, `piFinset J` has constant `∏_j B j`. -/
theorem OpBound.pi {γ δ : Type*} : ∀ {n : ℕ} (I : Fin n → Finset γ) (J : Fin n → Finset δ)
    (K : Fin n → γ → δ → ℂ) (B : Fin n → ℝ), (∀ j, OpBound (I j) (J j) (K j) (B j)) →
    OpBound (Fintype.piFinset I) (Fintype.piFinset J) (fun v w => ∏ j, K j (v j) (w j))
      (∏ j, B j)
  | 0, I, J, K, B, _ => by
    refine OpBound.trivial (fun v w => by simp) ?_
    simp
  | n + 1, I, J, K, B, h => by
    have ih := (h 0).prod (OpBound.pi (Fin.tail I) (Fin.tail J) (fun j => K j.succ)
      (fun j => B j.succ) fun j => h j.succ)
    have hb := ih.of_bij (V' := Fintype.piFinset I) (W' := Fintype.piFinset J)
      (fun v => (v 0, Fin.tail v)) (fun x => (Fin.cons x.1 x.2 : Fin (n + 1) → γ))
      (fun v hv => by
        rw [Fintype.mem_piFinset] at hv
        exact mem_product.2 ⟨hv 0, Fintype.mem_piFinset.2 fun j => hv j.succ⟩)
      (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_product.1 hx
        rw [Fintype.mem_piFinset] at h2 ⊢
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using h1
        · simpa [Fin.tail] using h2 j)
      (fun v _ => Fin.cons_self_tail v) (fun x _ => by simp)
      (fun w => (w 0, Fin.tail w)) (fun x => (Fin.cons x.1 x.2 : Fin (n + 1) → δ))
      (fun v hv => by
        rw [Fintype.mem_piFinset] at hv
        exact mem_product.2 ⟨hv 0, Fintype.mem_piFinset.2 fun j => hv j.succ⟩)
      (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_product.1 hx
        rw [Fintype.mem_piFinset] at h2 ⊢
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using h1
        · simpa [Fin.tail] using h2 j)
      (fun v _ => Fin.cons_self_tail v) (fun x _ => by simp)
    rw [Fin.prod_univ_succ]
    refine hb.congr fun v _ w _ => ?_
    rw [Fin.prod_univ_succ]
    rfl

end CollatzPosDens.Level.KorobovProof
