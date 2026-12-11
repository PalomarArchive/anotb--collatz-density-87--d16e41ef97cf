module

public import Level.KorobovProof.Tuples

/-!
# The finite moment identity

Blueprint milestone C, last item. A finite Fourier grid realizes the mean-value count exactly:
for periods `P_j > k X^(j+1)` (kept symbolic),

    (∏_j P_j) · J_{k,n}(X) = ∑_{c ∈ ∏_j [0, P_j)} |∑_{y ∈ [1,X]} e(∑_j c_j y^(j+1) / P_j)|^(2k).

Each coordinate difference of power sums has absolute value `< P_j`, so the grid orthogonality
`∑_{c < P} e(c d / P) = P [P ∣ d]` detects `d = 0` exactly. No integration is used.
-/

@[expose] public section

open Finset ComplexConjugate

namespace CollatzPosDens.Level.KorobovProof

/-- Grid orthogonality on `∏_j [0, P_j)`. -/
theorem sum_grid_ex {n : ℕ} (P : Fin n → ℕ) (hP : ∀ j, 0 < P j) (d : Fin n → ℤ) :
    ∑ c ∈ Fintype.piFinset (fun j => range (P j)), ∏ j, ex ((c j : ℝ) * (d j : ℝ) / P j) =
      if ∀ j, (P j : ℤ) ∣ d j then ∏ j, (P j : ℂ) else 0 := by
  rw [← prod_univ_sum (fun j => range (P j)) (fun j (cj : ℕ) => ex ((cj : ℝ) * (d j : ℝ) / P j))]
  simp_rw [sum_range_ex (hP _)]
  rw [prod_ite_zero]
  simp only [mem_univ, true_implies]

/-- Power sums of two tuples agree iff every coordinate difference is divisible by `P_j`. -/
theorem psum_eq_iff_dvd {n k X : ℕ} (P : Fin n → ℕ) (hP : ∀ j, k * X ^ (j.1 + 1) < P j)
    {z z' : Fin k → ℕ} (hz : z ∈ tuples k X) (hz' : z' ∈ tuples k X) :
    (∀ j, (P j : ℤ) ∣ ((psum n z j : ℤ) - psum n z' j)) ↔ psum n z = psum n z' := by
  constructor
  · intro h
    funext j
    have hb := psum_bounds (n := n) hz j
    have hb' := psum_bounds (n := n) hz' j
    have hPj := hP j
    generalize k * X ^ (j.1 + 1) = M at hb hb' hPj
    have h2 : |(psum n z j : ℤ) - psum n z' j| < P j := by
      rw [abs_sub_lt_iff]
      omega
    have := Int.eq_zero_of_abs_lt_dvd (h j) h2
    omega
  · intro h j
    rw [h, sub_self]
    exact dvd_zero _

/-- **The finite moment identity.** -/
theorem moment_identity {n k X : ℕ} (P : Fin n → ℕ) (hP : ∀ j, k * X ^ (j.1 + 1) < P j) :
    (∏ j, (P j : ℝ)) * vinoJ n k X =
      ∑ c ∈ Fintype.piFinset (fun j => range (P j)),
        ‖∑ y ∈ Icc 1 X, ex (∑ j, (c j : ℝ) / P j * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * k) := by
  have hP0 : ∀ j, 0 < P j := fun j => lt_of_le_of_lt (Nat.zero_le _) (hP j)
  have hc : ∀ c : Fin n → ℕ,
      ((‖∑ y ∈ Icc 1 X, ex (∑ j, (c j : ℝ) / P j * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * k) : ℝ) : ℂ) =
        ∑ z ∈ tuples k X, ∑ z' ∈ tuples k X,
          ∏ j, ex ((c j : ℝ) * (((psum n z j : ℤ) - psum n z' j : ℤ) : ℝ) / P j) := by
    intro c
    rw [← norm_pow, show 2 * k = k * 2 by ring, pow_mul, norm_pow, Complex.ofReal_pow,
      ← Complex.mul_conj', pow_sum_expand_one n k X (fun j => (c j : ℝ) / P j), map_sum,
      sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
    rw [← ex_neg, ← ex_add, ← ex_sum]
    congr 1
    push_cast
    rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  apply Complex.ofReal_injective
  symm
  calc ((∑ c ∈ Fintype.piFinset (fun j => range (P j)),
        ‖∑ y ∈ Icc 1 X, ex (∑ j, (c j : ℝ) / P j * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * k) : ℝ) : ℂ)
      = ∑ c ∈ Fintype.piFinset (fun j => range (P j)), ∑ z ∈ tuples k X, ∑ z' ∈ tuples k X,
          ∏ j, ex ((c j : ℝ) * (((psum n z j : ℤ) - psum n z' j : ℤ) : ℝ) / P j) := by
        rw [Complex.ofReal_sum]
        exact sum_congr rfl fun c _ => hc c
    _ = ∑ z ∈ tuples k X, ∑ z' ∈ tuples k X, ∑ c ∈ Fintype.piFinset (fun j => range (P j)),
          ∏ j, ex ((c j : ℝ) * (((psum n z j : ℤ) - psum n z' j : ℤ) : ℝ) / P j) := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_comm
    _ = ∑ z ∈ tuples k X, ∑ z' ∈ tuples k X,
          (if psum n z = psum n z' then ∏ j, (P j : ℂ) else 0) := by
        refine sum_congr rfl fun z hz => sum_congr rfl fun z' hz' => ?_
        rw [sum_grid_ex P hP0 (fun j => (psum n z j : ℤ) - psum n z' j)]
        exact if_congr (psum_eq_iff_dvd P hP hz hz') rfl rfl
    _ = (((∏ j, (P j : ℝ)) * vinoJ n k X : ℝ) : ℂ) := by
        rw [← sum_product' (f := fun z z' => if psum n z = psum n z' then ∏ j, (P j : ℂ) else 0),
          ← sum_filter, sum_const, nsmul_eq_mul, vinoJ]
        push_cast
        ring

end CollatzPosDens.Level.KorobovProof
