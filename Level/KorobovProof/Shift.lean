module

public import Level.KorobovProof.Denom

/-!
# D2: the shift average

Reconstruction §4, (4). Shifting a window of length `L` by `d` changes its sum by at most `2d`.
Averaging over the shifts `d = τ y z`, `y, z ∈ [1, X]` (`X = 3^b`, `τ = 2·3^(b-1)`) and exchanging
the sums turns each window into an average of the double sums
`S_x = ∑_{y,z} e3 t (a 2^x (2^τ)^(yz))`, whose norm is `‖dsum n X ξ‖` for the reduced
coefficients of `xiD_reduced`. Hence (`window_le_of_dsum`):

    ‖∑_{x ∈ [x₀, x₀+L)} e3 t (a 2^x)‖ ≤ L σ / X² + 2 τ X²

for any `σ` bounding `‖dsum n X (a_j/Q_j)‖` over all reduced coefficient vectors satisfying (5).
-/

@[expose] public section

open Finset
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

open DesignP

/-- **Shift of a window.** For `‖f‖ = 1`, shifting `[x₀, x₀+L)` by `d` costs at most `2d`. -/
theorem norm_sub_shift_le (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ = 1) (x₀ L d : ℕ) :
    ‖∑ x ∈ Ico x₀ (x₀ + L), f x - ∑ x ∈ Ico x₀ (x₀ + L), f (x + d)‖ ≤ 2 * d := by
  rw [sum_Ico_add' f x₀ (x₀ + L) d]
  have h1 := sum_Ico_consecutive f (show x₀ ≤ x₀ + L by omega)
    (show x₀ + L ≤ x₀ + L + d by omega)
  have h2 := sum_Ico_consecutive f (show x₀ ≤ x₀ + d by omega)
    (show x₀ + d ≤ x₀ + L + d by omega)
  rw [show x₀ + L + d = x₀ + d + L by ring] at h1 h2
  have e : ∑ x ∈ Ico x₀ (x₀ + L), f x - ∑ x ∈ Ico (x₀ + d) (x₀ + L + d), f x =
      ∑ x ∈ Ico x₀ (x₀ + d), f x - ∑ x ∈ Ico (x₀ + L) (x₀ + d + L), f x := by
    rw [show x₀ + L + d = x₀ + d + L by ring]
    linear_combination h1 - h2
  have hb : ∀ a c : ℕ, ‖∑ x ∈ Ico a (a + c), f x‖ ≤ c := fun a c => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [hf]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := hb x₀ d
  have := hb (x₀ + L) d
  rw [show x₀ + d + L = x₀ + L + d by ring]
  linarith

/-- `‖S_x‖ = ‖dsum n X ξ‖` with `ξ = xiD`. -/
theorem norm_Sx {t b n : ℕ} (htb : t ≤ b * (n + 1)) {u : ℤ}
    (hτ : (2 : ℤ) ^ (2 * 3 ^ (b - 1)) = 1 + u * 3 ^ b) (A : ℤ) (X : ℕ) :
    ‖∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, e3 t (A * 2 ^ (2 * 3 ^ (b - 1) * (y * z)))‖ =
      ‖dsum n X (xiD n b t u A)‖ := by
  have h : ∀ y z : ℕ, e3 t (A * 2 ^ (2 * 3 ^ (b - 1) * (y * z))) =
      ex (((A * Mcoef n (u * 3 ^ b) 0 : ℤ) : ℝ) / ((n ! * 3 ^ t : ℕ) : ℝ)) *
        ex (∑ i : Fin n, xiD n b t u A i * (y : ℝ) ^ (i.1 + 1) * (z : ℝ) ^ (i.1 + 1)) := by
    intro y z
    rw [pow_mul, hτ, phase_poly htb u A (y * z)]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [xiD]
    push_cast
    ring
  simp only [h, ← mul_sum, norm_mul, norm_ex, one_mul]
  rfl

/-- **The window from the double sums.** -/
theorem window_le_of_dsum {t b n : ℕ} (hb : 1 ≤ b) (hbn : b * n < t) (htb : t ≤ b * (n + 1))
    (hfac : n ! < 3 ^ b) {σ : ℝ}
    (hσ : ∀ (a' : Fin n → ℤ) (Q : Fin n → ℕ), (∀ i, 0 < Q i) →
      (∀ i, IsCoprime (a' i) (Q i : ℤ)) →
      (∀ i, (3 ^ b) ^ (n - (i.1 + 1)) ≤ Q i ∧ Q i ≤ (3 ^ b) ^ (n - (i.1 + 1) + 2)) →
      ‖dsum n (3 ^ b) (fun i => (a' i : ℝ) / Q i)‖ ≤ σ)
    {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (x₀ L : ℕ) :
    ‖∑ x ∈ Ico x₀ (x₀ + L), e3 t (a * 2 ^ x)‖ ≤
      L * σ / ((3 : ℝ) ^ b) ^ 2 + 2 * (2 * 3 ^ (b - 1)) * ((3 : ℝ) ^ b) ^ 2 := by
  obtain ⟨u, hu, hτ⟩ := two_pow_tau hb
  set X : ℕ := 3 ^ b with hXdef
  set τ : ℕ := 2 * 3 ^ (b - 1) with hτdef
  set f : ℕ → ℂ := fun x => e3 t (a * 2 ^ x)
  have hf : ∀ x, ‖f x‖ = 1 := fun x => norm_e3 _ _
  set V := ∑ x ∈ Ico x₀ (x₀ + L), f x
  have hS : ∀ x, ‖∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, f (x + τ * (y * z))‖ ≤ σ := by
    intro x
    have hA : ¬ (3 : ℤ) ∣ a * 2 ^ x := by
      intro h
      rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact ha h
      · have := Int.prime_three.dvd_of_dvd_pow h
        omega
    have e : ∀ y z : ℕ, f (x + τ * (y * z)) = e3 t (a * 2 ^ x * 2 ^ (τ * (y * z))) := by
      intro y z
      simp only [f, pow_add, mul_assoc]
    simp only [e]
    rw [norm_Sx htb hτ]
    choose a' Q hQ hcop heq hlo hup using fun i => xiD_reduced hbn htb hfac hu hA i
    rw [show xiD n b t u (a * 2 ^ x) = fun i => (a' i : ℝ) / Q i from funext heq]
    exact hσ a' Q hQ hcop fun i => ⟨hlo i, hup i⟩
  have hE : ∀ y ∈ Icc 1 X, ∀ z ∈ Icc 1 X,
      ‖V - ∑ x ∈ Ico x₀ (x₀ + L), f (x + τ * (y * z))‖ ≤ 2 * τ * (X : ℝ) ^ 2 := by
    intro y hy z hz
    refine (norm_sub_shift_le f hf x₀ L _).trans ?_
    have hyz : τ * (y * z) ≤ τ * X ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (mem_Icc.1 hy).2 (mem_Icc.1 hz).2)
    have : ((τ * (y * z) : ℕ) : ℝ) ≤ τ * (X : ℝ) ^ 2 := by exact_mod_cast hyz
    linarith
  have hX0 : (0 : ℝ) < X := by positivity
  have hcard : (#(Icc 1 X) : ℝ) = X := by simp
  have key : (X : ℝ) ^ 2 * ‖V‖ ≤ L * σ + (X : ℝ) ^ 2 * (2 * τ * (X : ℝ) ^ 2) := by
    have h1 : ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, V =
        ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, ∑ x ∈ Ico x₀ (x₀ + L), f (x + τ * (y * z)) +
        ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, (V - ∑ x ∈ Ico x₀ (x₀ + L), f (x + τ * (y * z))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun z _ => by ring
    have h2 : ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, ∑ x ∈ Ico x₀ (x₀ + L), f (x + τ * (y * z)) =
        ∑ x ∈ Ico x₀ (x₀ + L), ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, f (x + τ * (y * z)) :=
      (sum_congr rfl fun y _ => sum_comm).trans sum_comm
    calc (X : ℝ) ^ 2 * ‖V‖ = ‖∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, V‖ := by
          simp only [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, Nat.card_Icc,
            Nat.add_sub_cancel]
          ring
      _ ≤ ‖∑ x ∈ Ico x₀ (x₀ + L), ∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X, f (x + τ * (y * z))‖ +
          ‖∑ y ∈ Icc 1 X, ∑ z ∈ Icc 1 X,
            (V - ∑ x ∈ Ico x₀ (x₀ + L), f (x + τ * (y * z)))‖ := by
          rw [h1, h2]
          exact norm_add_le _ _
      _ ≤ ∑ _x ∈ Ico x₀ (x₀ + L), σ + ∑ _y ∈ Icc 1 X, ∑ _z ∈ Icc 1 X, 2 * τ * (X : ℝ) ^ 2 :=
          add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun x _ => hS x))
            ((norm_sum_le _ _).trans (sum_le_sum fun y hy =>
              (norm_sum_le _ _).trans (sum_le_sum fun z hz => hE y hy z hz)))
      _ = L * σ + (X : ℝ) ^ 2 * (2 * τ * (X : ℝ) ^ 2) := by
          simp only [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel,
            Nat.add_sub_cancel_left]
          ring
  have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
  have hV : ‖V‖ ≤ L * σ / (X : ℝ) ^ 2 + 2 * τ * (X : ℝ) ^ 2 := by
    rw [div_add' _ _ _ hX2.ne', le_div_iff₀ hX2]
    linarith
  simpa [X, τ] using hV

end CollatzPosDens.Level.KorobovProof
