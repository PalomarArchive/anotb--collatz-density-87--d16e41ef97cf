module

public import Level.KorobovProof.Phase
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# Tuples, power sums and the mean-value count

Blueprint milestone C, first layer (reconstruction §7, item C1).

* `tuples k X = [1, X]^k`, `psum n z = (∑_i z_i^(j+1))_{j < n}` (degree `j + 1` on axis `j`),
  `momentBox n k X = ∏_{j<n} [k, k X^(j+1)]`, `repCount n k X v = A(v)`, and the count
  `vinoJ n k X = #{(z, z') ∈ [1,X]^k × [1,X]^k | psum z = psum z'} = J_{k,n}(X)`.
* `psum_mem_box`, `card_tuples` (`= X^k`), `sum_repCount` (`∑_v A(v) = X^k`),
  `vinoJ_eq_sum_sq` (`J = ∑_v A(v)²`), `norm_fiber_sum_le` (`|∑_{m(z)=w} ∏_i d_{z_i}| ≤ A(w)`
  when `|d| ≤ 1`).
* `pow_sum_expand`: `(∑_{y ∈ [1,X]} c_y e(∑_j η_j y^(j+1)))^k
  = ∑_{z ∈ [1,X]^k} (∏_i c_{z_i}) e(∑_j η_j m_j(z))`.
* `exists_phase`: every `w : ℂ` has `c` with `‖c‖ ≤ 1` and `c w = ‖w‖`.
-/

@[expose] public section

open Finset ComplexConjugate

namespace CollatzPosDens.Level.KorobovProof

/-- `[1, X]^k`. -/
def tuples (k X : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Icc 1 X

/-- The power-sum vector: axis `j < n` carries degree `j + 1`. -/
def psum (n : ℕ) {k : ℕ} (z : Fin k → ℕ) : Fin n → ℕ := fun j => ∑ i, z i ^ (j.1 + 1)

/-- The box `∏_{j<n} [k, k X^(j+1)]` that contains every power-sum vector. -/
def momentBox (n k X : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun j => Icc k (k * X ^ (j.1 + 1))

/-- `A(v)`: the number of `k`-tuples from `[1, X]` with power-sum vector `v`. -/
def repCount (n k X : ℕ) (v : Fin n → ℕ) : ℕ := #{z ∈ tuples k X | psum n z = v}

/-- `J_{k,n}(X)`: the number of pairs of `k`-tuples from `[1, X]` with equal power sums of
degrees `1, …, n`. -/
def vinoJ (n k X : ℕ) : ℕ := #{p ∈ tuples k X ×ˢ tuples k X | psum n p.1 = psum n p.2}

theorem card_tuples (k X : ℕ) : #(tuples k X) = X ^ k := by
  simp [tuples, Fintype.card_piFinset]

theorem psum_bounds {n k X : ℕ} {z : Fin k → ℕ} (hz : z ∈ tuples k X) (j : Fin n) :
    k ≤ psum n z j ∧ psum n z j ≤ k * X ^ (j.1 + 1) := by
  rw [tuples, Fintype.mem_piFinset] at hz
  constructor
  · calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ psum n z j := sum_le_sum fun i _ => Nat.one_le_pow _ _ (mem_Icc.1 (hz i)).1
  · calc psum n z j ≤ ∑ _i : Fin k, X ^ (j.1 + 1) :=
          sum_le_sum fun i _ => Nat.pow_le_pow_left (mem_Icc.1 (hz i)).2 _
      _ = k * X ^ (j.1 + 1) := by simp

theorem psum_mem_box {n k X : ℕ} {z : Fin k → ℕ} (hz : z ∈ tuples k X) :
    psum n z ∈ momentBox n k X :=
  Fintype.mem_piFinset.2 fun j => mem_Icc.2 (psum_bounds hz j)

/-- `∑_v A(v) = X^k`. -/
theorem sum_repCount (n k X : ℕ) : ∑ v ∈ momentBox n k X, repCount n k X v = X ^ k := by
  rw [← card_tuples]
  exact (card_eq_sum_card_fiberwise fun z hz => psum_mem_box hz).symm

/-- `J = ∑_v A(v)²`. -/
theorem vinoJ_eq_sum_sq (n k X : ℕ) :
    vinoJ n k X = ∑ v ∈ momentBox n k X, repCount n k X v ^ 2 := by
  rw [vinoJ, card_eq_sum_card_fiberwise (f := fun p => psum n p.1) (t := momentBox n k X)
    fun p hp => psum_mem_box (mem_product.1 (mem_filter.1 hp).1).1]
  refine sum_congr rfl fun v _ => ?_
  rw [sq, repCount, ← card_product]
  congr 1
  ext ⟨z, z'⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hz, hz'⟩, he⟩, rfl⟩
    exact ⟨⟨hz, rfl⟩, hz', he.symm⟩
  · rintro ⟨⟨hz, rfl⟩, hz', he⟩
    exact ⟨⟨⟨hz, hz'⟩, he.symm⟩, rfl⟩

/-- `|∑_{m(z)=w} ∏_i d_{z_i}| ≤ A(w)` when every `|d_y| ≤ 1`. -/
theorem norm_fiber_sum_le {n k X : ℕ} (d : ℕ → ℂ) (hd : ∀ y, ‖d y‖ ≤ 1) (w : Fin n → ℕ) :
    ‖∑ z ∈ tuples k X with psum n z = w, ∏ i, d (z i)‖ ≤ repCount n k X w := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ tuples k X with psum n z = w, ‖∏ i, d (z i)‖
      ≤ ∑ z ∈ tuples k X with psum n z = w, (1 : ℝ) := by
        refine sum_le_sum fun z _ => ?_
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hd _
    _ = repCount n k X w := by simp [repCount]

/-- **Expansion of a `k`-th power.** -/
theorem pow_sum_expand (n k X : ℕ) (c : ℕ → ℂ) (η : Fin n → ℝ) :
    (∑ y ∈ Icc 1 X, c y * ex (∑ j, η j * (y : ℝ) ^ (j.1 + 1))) ^ k =
      ∑ z ∈ tuples k X, (∏ i, c (z i)) * ex (∑ j, η j * (psum n z j : ℝ)) := by
  rw [← Fin.prod_const k, tuples, prod_univ_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib, ← ex_sum]
  congr 2
  simp only [psum, Nat.cast_sum, Nat.cast_pow, mul_sum]
  exact sum_comm

theorem pow_sum_expand_one (n k X : ℕ) (η : Fin n → ℝ) :
    (∑ y ∈ Icc 1 X, ex (∑ j, η j * (y : ℝ) ^ (j.1 + 1))) ^ k =
      ∑ z ∈ tuples k X, ex (∑ j, η j * (psum n z j : ℝ)) := by
  simpa using pow_sum_expand n k X (fun _ => 1) η

/-- A phase of modulus `≤ 1` turning `w` into `‖w‖`. -/
theorem exists_phase (w : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * w = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, by simp, by simp [hw]⟩
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  refine ⟨conj w / ‖w‖, ?_, ?_⟩
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hw)]
  · rw [div_mul_eq_mul_div, mul_comm (conj w) w, Complex.mul_conj', sq, mul_div_assoc,
      div_self hn, mul_one]

end CollatzPosDens.Level.KorobovProof
