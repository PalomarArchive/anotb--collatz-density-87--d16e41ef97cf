module

public import Level.KorobovProof.Tuples
public import Level.KorobovProof.Fourier1

/-!
# The two Hölder steps and the double-sum inequality

Blueprint milestone C (reconstruction §2 and §7, item C2), composed with B2 into inequality (1):

    |S|^(k²) ≤ X^(2k(k-1)) · J_{k,n}(X) · ∏_j B_j,   B_j = min(U_j, √Q_j + U_j/√Q_j),  U_j = k X^j,

for `S = ∑_{y,z ∈ [1,X]} e(∑_j ξ_j y^j z^j)`.

* `holder_outer`: Hölder over the outer variable and expansion of the `k`-th power give
  `|S|^k ≤ X^(k-1) |∑_{z ∈ [1,X]^k} T(m(z))|` with `T(v) = ∑_y c_y e(∑_j ξ_j v_j y^j)`, `|c| ≤ 1`.
* `holder_inner`: Hölder over tuples and a second expansion give
  `(∑_z |T(m(z))|)^k ≤ X^(k(k-1)) |∑_{v,w} α_v F_{vw} β_w|` with `|α|, |β| ≤ A`.
* `holder_double` (C2): for any operator bound `B` of `F_{vw} = ∏_j e(ξ_j v_j w_j)` on the
  moment box, `|S|^(k²) ≤ X^(2k(k-1)) J B`. The coefficients `ξ_j` are arbitrary reals.
* `double_sum_bound` (inequality (1)): rational `ξ_j = a_j / Q_j` in lowest terms.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.KorobovProof

/-- `S = ∑_{y,z ∈ [1,X]} e(∑_{j<n} ξ_j y^(j+1) z^(j+1))`. -/
noncomputable def dsum (n X : ℕ) (ξ : Fin n → ℝ) : ℂ :=
  ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, ex (∑ j, ξ j * (y : ℝ) ^ (j.1 + 1) * (z : ℝ) ^ (j.1 + 1))

/-- The moment kernel `F_{vw} = ∏_j e(ξ_j v_j w_j)`. -/
noncomputable def kern {n : ℕ} (ξ : Fin n → ℝ) (v w : Fin n → ℕ) : ℂ :=
  ∏ j, ex (ξ j * v j * w j)

/-- The inner sum after the first expansion. -/
noncomputable def tsum' (n X : ℕ) (ξ : Fin n → ℝ) (c : ℕ → ℂ) (v : Fin n → ℕ) : ℂ :=
  ∑ y ∈ Icc 1 X, c y * ex (∑ j, ξ j * v j * (y : ℝ) ^ (j.1 + 1))

/-- `(∑_{i∈s} f i)^k ≤ #s^(k-1) ∑_{i∈s} f i^k` for `f ≥ 0`, `k ≥ 1`. -/
theorem pow_sum_le' {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {k : ℕ}
    (hk : 1 ≤ k) : (∑ i ∈ s, f i) ^ k ≤ (#s : ℝ) ^ (k - 1) * ∑ i ∈ s, f i ^ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow hf k'

/-- A sum of nonnegative reals equals the norm of the same sum in `ℂ`. -/
theorem real_sum_eq_norm {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {z : ℂ} (h : ((∑ i ∈ s, f i : ℝ) : ℂ) = z) : ∑ i ∈ s, f i = ‖z‖ := by
  rw [← h, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg hf)]

/-- **First Hölder step.** -/
theorem holder_outer {n k X : ℕ} (hk : 1 ≤ k) (ξ : Fin n → ℝ) :
    ∃ c : ℕ → ℂ, (∀ y, ‖c y‖ ≤ 1) ∧
      ‖dsum n X ξ‖ ^ k ≤ (X : ℝ) ^ (k - 1) * ‖∑ z ∈ tuples k X, tsum' n X ξ c (psum n z)‖ := by
  set s : ℕ → ℂ := fun y => ∑ z ∈ Icc 1 X, ex (∑ j, ξ j * (y : ℝ) ^ (j.1 + 1) * (z : ℝ) ^ (j.1 + 1))
  choose c hc1 hc using fun y => exists_phase (s y ^ k)
  refine ⟨c, hc1, ?_⟩
  have hs : ∀ y : ℕ, s y ^ k =
      ∑ z ∈ tuples k X, ex (∑ j, ξ j * psum n z j * (y : ℝ) ^ (j.1 + 1)) := by
    intro y
    have := pow_sum_expand_one n k X (fun j => ξ j * (y : ℝ) ^ (j.1 + 1))
    rw [this]
    refine sum_congr rfl fun z _ => ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    ring
  have h3 : ((∑ y ∈ Icc 1 X, ‖s y‖ ^ k : ℝ) : ℂ) = ∑ z ∈ tuples k X, tsum' n X ξ c (psum n z) := by
    rw [Complex.ofReal_sum, sum_congr rfl fun y _ => by
      rw [← norm_pow, ← hc y, hs y]]
    simp only [tsum', mul_sum]
    exact sum_comm
  have h1 : ‖dsum n X ξ‖ ≤ ∑ y ∈ Icc 1 X, ‖s y‖ := norm_sum_le _ _
  calc ‖dsum n X ξ‖ ^ k ≤ (∑ y ∈ Icc 1 X, ‖s y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
    _ ≤ (#(Icc 1 X) : ℝ) ^ (k - 1) * ∑ y ∈ Icc 1 X, ‖s y‖ ^ k :=
        pow_sum_le' _ (fun _ _ => norm_nonneg _) hk
    _ = _ := by
        rw [real_sum_eq_norm (fun _ _ => by positivity) h3]
        simp

/-- **Second Hölder step and tuple grouping.** -/
theorem holder_inner {n k X : ℕ} (hk : 1 ≤ k) (ξ : Fin n → ℝ) (c : ℕ → ℂ) (hc : ∀ y, ‖c y‖ ≤ 1) :
    ∃ α β : (Fin n → ℕ) → ℂ, (∀ v, ‖α v‖ ≤ repCount n k X v) ∧
      (∀ w, ‖β w‖ ≤ repCount n k X w) ∧
      (∑ z ∈ tuples k X, ‖tsum' n X ξ c (psum n z)‖) ^ k ≤ (X : ℝ) ^ (k * (k - 1)) *
        ‖∑ v ∈ momentBox n k X, α v * ∑ w ∈ momentBox n k X, kern ξ v w * β w‖ := by
  choose d hd1 hd using fun v => exists_phase (tsum' n X ξ c v ^ k)
  set β : (Fin n → ℕ) → ℂ := fun w => ∑ y ∈ tuples k X with psum n y = w, ∏ i, c (y i)
  refine ⟨fun v => repCount n k X v * d v, β, fun v => ?_, fun w => norm_fiber_sum_le c hc w, ?_⟩
  · rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hd1 v)
  have hT : ∀ v, tsum' n X ξ c v ^ k =
      ∑ w ∈ momentBox n k X, kern ξ v w * β w := by
    intro v
    rw [tsum', pow_sum_expand n k X c (fun j => ξ j * v j),
      ← sum_fiberwise_of_maps_to (g := psum n) (t := momentBox n k X) fun y hy => psum_mem_box hy]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [(mem_filter.1 hy).2, kern, ← ex_sum, mul_comm]
  have h3 : ((∑ z ∈ tuples k X, ‖tsum' n X ξ c (psum n z)‖ ^ k : ℝ) : ℂ) =
      ∑ v ∈ momentBox n k X, (repCount n k X v * d v) *
        ∑ w ∈ momentBox n k X, kern ξ v w * β w := by
    rw [Complex.ofReal_sum, sum_congr rfl fun z _ => by rw [← norm_pow, ← hd, hT],
      ← sum_fiberwise_of_maps_to (g := psum n) (t := momentBox n k X) fun z hz => psum_mem_box hz]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul, repCount]
    ring
  calc (∑ z ∈ tuples k X, ‖tsum' n X ξ c (psum n z)‖) ^ k
      ≤ (#(tuples k X) : ℝ) ^ (k - 1) * ∑ z ∈ tuples k X, ‖tsum' n X ξ c (psum n z)‖ ^ k :=
        pow_sum_le' _ (fun _ _ => norm_nonneg _) hk
    _ = _ := by
        rw [real_sum_eq_norm (fun _ _ => by positivity) h3, card_tuples, Nat.cast_pow, ← pow_mul]

/-- **C2.** The two Hölder steps with an arbitrary operator bound for the moment kernel. -/
theorem holder_double {n k X : ℕ} (hk : 1 ≤ k) (ξ : Fin n → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : OpBound (momentBox n k X) (momentBox n k X) (kern ξ) B) :
    ‖dsum n X ξ‖ ^ (k ^ 2) ≤ (X : ℝ) ^ (2 * k * (k - 1)) * vinoJ n k X * B := by
  obtain ⟨c, hc1, h1⟩ := holder_outer (X := X) hk ξ
  obtain ⟨α, β, hα, hβ, h2⟩ := holder_inner hk ξ c hc1
  have hJ : ∀ γ : (Fin n → ℕ) → ℂ, (∀ v, ‖γ v‖ ≤ repCount n k X v) →
      ∑ v ∈ momentBox n k X, ‖γ v‖ ^ 2 ≤ vinoJ n k X := by
    intro γ hγ
    rw [vinoJ_eq_sum_sq, Nat.cast_sum]
    gcongr with v
    push_cast
    exact pow_le_pow_left₀ (norm_nonneg _) (hγ v) 2
  have h3 : ‖∑ v ∈ momentBox n k X, α v * ∑ w ∈ momentBox n k X, kern ξ v w * β w‖ ≤
      B * vinoJ n k X := by
    have h := hB.bilinear α β
    have h' : ‖∑ v ∈ momentBox n k X, α v * ∑ w ∈ momentBox n k X, kern ξ v w * β w‖ ^ 2 ≤
        (B * vinoJ n k X) ^ 2 := by
      calc _ ≤ _ := h
        _ ≤ B ^ 2 * (vinoJ n k X : ℝ) * vinoJ n k X := by
            gcongr
            · exact hJ α hα
            · exact hJ β hβ
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  calc ‖dsum n X ξ‖ ^ (k ^ 2) = (‖dsum n X ξ‖ ^ k) ^ k := by rw [sq, pow_mul]
    _ ≤ ((X : ℝ) ^ (k - 1) * ∑ z ∈ tuples k X, ‖tsum' n X ξ c (psum n z)‖) ^ k := by
        refine pow_le_pow_left₀ (by positivity) (h1.trans ?_) k
        gcongr
        exact norm_sum_le _ _
    _ = (X : ℝ) ^ ((k - 1) * k) * (∑ z ∈ tuples k X, ‖tsum' n X ξ c (psum n z)‖) ^ k := by
        rw [mul_pow, ← pow_mul]
    _ ≤ (X : ℝ) ^ ((k - 1) * k) * ((X : ℝ) ^ (k * (k - 1)) * (B * vinoJ n k X)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = (X : ℝ) ^ (2 * k * (k - 1)) * vinoJ n k X * B := by
        rw [show 2 * k * (k - 1) = (k - 1) * k + k * (k - 1) by ring, pow_add]
        ring

/-- **Inequality (1).** For `ξ_j = a_j / Q_j` with `gcd(a_j, Q_j) = 1`, `Q_j ≥ 1`, `k ≥ 1`:
`|S|^(k²) ≤ X^(2k(k-1)) J ∏_j min(U_j, √Q_j + U_j/√Q_j)` with `U_j = k X^(j+1)`. -/
theorem double_sum_bound {n k X : ℕ} (hk : 1 ≤ k) (a : Fin n → ℤ) (Q : Fin n → ℕ)
    (hQ : ∀ j, 0 < Q j) (ha : ∀ j, IsCoprime (a j) (Q j : ℤ)) :
    ‖dsum n X (fun j => (a j : ℝ) / Q j)‖ ^ (k ^ 2) ≤
      (X : ℝ) ^ (2 * k * (k - 1)) * vinoJ n k X *
        ∏ j, min ((k : ℝ) * X ^ (j.1 + 1))
          (Real.sqrt (Q j) + (k : ℝ) * X ^ (j.1 + 1) / Real.sqrt (Q j)) := by
  have hU : ∀ j : Fin n, ((k * X ^ (j.1 + 1) + 1 - k : ℕ) : ℝ) ≤ (k : ℝ) * X ^ (j.1 + 1) := by
    intro j
    have : k * X ^ (j.1 + 1) + 1 - k ≤ k * X ^ (j.1 + 1) := by
      generalize k * X ^ (j.1 + 1) = M
      omega
    exact_mod_cast this
  refine holder_double hk _ (prod_nonneg fun j _ => le_min (by positivity) (by positivity)) ?_
  exact opBound_box Q hQ a ha (fun _ => k) (fun j => k * X ^ (j.1 + 1)) _ hU

end CollatzPosDens.Level.KorobovProof
