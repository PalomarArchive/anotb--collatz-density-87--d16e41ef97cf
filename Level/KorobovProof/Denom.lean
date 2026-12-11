module

public import Level.FormA.Korobov
public import Level.KorobovProof.Holder
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# D1: factorial clearing and the denominators of the phase polynomial

Reconstruction §4. With `X = 3^b`, `2^τ = 1 + u 3^b` (`3 ∤ u`, `τ = 2·3^(b-1)`) and
`b n < t ≤ b (n+1)`:

* `e3_eq_ex`: the bridge `e3 t z = ex (z / 3^t)`.
* `two_pow_tau`: `2^(2·3^(b-1)) = 1 + u 3^b` with `3 ∤ u`.
* `binom_trunc`: `(1 + v)^w ≡ ∑_{i ≤ n} C(w,i) v^i (mod 3^t)` when `3^t ∣ v^(n+1)`.
* `fact_mul_trunc`: the integer identity `n! ∑_{i≤n} v^i C(w,i) = ∑_{j≤n} M_j w^j`, with
  `M_j = ∑_i (n!/i!) v^i [W^j](W)_i` (`descPochhammer` coefficients). No division by `n!`.
* `Mcoef_eq`, `hcoef_congr`, `hcoef_split`: `M_j = 3^(bj) h_j`, `h_j ≡ (n!/j!) u^j (mod 3^b)`,
  hence `h_j = 3^e h'` with `3 ∤ h'` and `3^e ∣ n!` (using `n! < 3^b`).
* `phase_poly`: `e3 t (A (1 + u 3^b)^w) = ex(ξ₀) · ex(∑_{j=1}^n ξ_j w^j)`, `ξ_j = A M_j/(n! 3^t)`.
* `exists_reduced`, `denom_bounds`, `xiD_reduced` (5): each `ξ_j = a_j / Q_j` in lowest terms with
  `X^(n-j) ≤ Q_j ≤ X^(n-j+2)`. Proved by cross-multiplication and coprimality only.
-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

open DesignP

/-- **The bridge** from the repo's character `e3` to `ex`. -/
theorem e3_eq_ex (t : ℕ) (z : ℤ) : e3 t z = ex (z / 3 ^ t) := by
  have : NeZero (3 ^ t) := ⟨by positivity⟩
  rw [e3, ← ex_intCast_div (3 ^ t) z]
  congr 1
  push_cast
  ring

/-- `2^(2·3^(b-1)) = 1 + u 3^b` with `3 ∤ u`. -/
theorem two_pow_tau {b : ℕ} (hb : 1 ≤ b) :
    ∃ u : ℤ, ¬ (3 : ℤ) ∣ u ∧ (2 : ℤ) ^ (2 * 3 ^ (b - 1)) = 1 + u * 3 ^ b := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  obtain ⟨w, hw⟩ := three_pow_dvd_two_pow_sub_one m
  refine ⟨w, ?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact not_three_pow_dvd_two_pow_sub_one m ⟨v, by rw [hw]; ring⟩
  · simp only [Nat.add_sub_cancel]
    linear_combination hw

/-- **Binomial truncation.** -/
theorem binom_trunc (v : ℤ) {n t : ℕ} (hv : (3 : ℤ) ^ t ∣ v ^ (n + 1)) (w : ℕ) :
    ∃ c : ℤ, (1 + v) ^ w = ∑ i ∈ range (n + 1), v ^ i * (w.choose i : ℤ) + 3 ^ t * c := by
  have hz : ∑ i ∈ Ico (w + 1) (w + n + 1), v ^ i * (w.choose i : ℤ) = 0 :=
    sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_Ico] at hi; omega)]
      simp
  have h1 : (1 + v) ^ w = ∑ i ∈ range (w + n + 1), v ^ i * (w.choose i : ℤ) := by
    rw [← sum_range_add_sum_Ico _ (show w + 1 ≤ w + n + 1 by omega), hz, add_zero, add_comm,
      add_pow]
    simp only [one_pow, mul_one]
  have hd : (3 : ℤ) ^ t ∣ ∑ i ∈ Ico (n + 1) (w + n + 1), v ^ i * (w.choose i : ℤ) :=
    dvd_sum fun i hi => by
      rw [mem_Ico] at hi
      exact Dvd.dvd.mul_right (hv.trans (pow_dvd_pow v hi.1)) _
  obtain ⟨c, hc⟩ := hd
  exact ⟨c, by rw [h1, ← sum_range_add_sum_Ico _ (show n + 1 ≤ w + n + 1 by omega), hc]⟩

/-- `[W^j] (W)_i`, the coefficients of the falling factorial. -/
noncomputable def dcoef (i j : ℕ) : ℤ := (descPochhammer ℤ i).coeff j

theorem dcoef_self (j : ℕ) : dcoef j j = 1 := by
  have h := (monic_descPochhammer ℤ j).coeff_natDegree
  rwa [descPochhammer_natDegree] at h

theorem dcoef_eq_zero {i j : ℕ} (h : i < j) : dcoef i j = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; exact h)

theorem sum_dcoef {i n : ℕ} (hi : i ≤ n) (w : ℕ) :
    ∑ j ∈ range (n + 1), dcoef i j * (w : ℤ) ^ j = (i ! : ℤ) * w.choose i := by
  have h := (eval_eq_sum_range' (p := descPochhammer ℤ i) (n := n + 1)
    (by rw [descPochhammer_natDegree]; omega) (w : ℤ)).symm
  simp only [dcoef]
  rw [h, descPochhammer_eval_eq_descFactorial ℤ w i, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

/-- `M_j = ∑_{i ≤ n} (n!/i!) v^i [W^j](W)_i`. -/
noncomputable def Mcoef (n : ℕ) (v : ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), ((n ! / i ! : ℕ) : ℤ) * v ^ i * dcoef i j

/-- **Factorial clearing**, an integer identity. -/
theorem fact_mul_trunc (n : ℕ) (v : ℤ) (w : ℕ) :
    (n ! : ℤ) * ∑ i ∈ range (n + 1), v ^ i * (w.choose i : ℤ) =
      ∑ j ∈ range (n + 1), Mcoef n v j * (w : ℤ) ^ j := by
  simp only [Mcoef, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have e : ∑ j ∈ range (n + 1), ((n ! / i ! : ℕ) : ℤ) * v ^ i * dcoef i j * (w : ℤ) ^ j =
      ((n ! / i ! : ℕ) : ℤ) * v ^ i * ∑ j ∈ range (n + 1), dcoef i j * (w : ℤ) ^ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e, sum_dcoef hi' w]
  have hf : ((n ! / i ! : ℕ) : ℤ) * (i ! : ℤ) = n ! := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')
  linear_combination (-(v ^ i * (w.choose i : ℤ))) * hf

/-- `h_j = ∑_i (n!/i!) u^i 3^(b(i-j)) [W^j](W)_i`. -/
noncomputable def hcoef (n : ℕ) (u : ℤ) (b j : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), ((n ! / i ! : ℕ) : ℤ) * u ^ i * 3 ^ (b * (i - j)) * dcoef i j

theorem Mcoef_eq (n : ℕ) (u : ℤ) (b j : ℕ) :
    Mcoef n (u * 3 ^ b) j = 3 ^ (b * j) * hcoef n u b j := by
  simp only [Mcoef, hcoef, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_or_ge i j with h | h
  · simp [dcoef_eq_zero h]
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    rw [Nat.add_sub_cancel_left, mul_pow, ← pow_mul, show b * (j + d) = b * j + b * d by ring,
      pow_add]
    ring

theorem hcoef_congr (n : ℕ) (u : ℤ) (b : ℕ) {j : ℕ} (hj : j ≤ n) :
    ∃ z : ℤ, hcoef n u b j = ((n ! / j ! : ℕ) : ℤ) * u ^ j + 3 ^ b * z := by
  have hd : (3 : ℤ) ^ b ∣ ∑ i ∈ (range (n + 1)).erase j,
      ((n ! / i ! : ℕ) : ℤ) * u ^ i * 3 ^ (b * (i - j)) * dcoef i j :=
    dvd_sum fun i hi => by
      rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with h | h
      · simp [dcoef_eq_zero h]
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left
          (pow_dvd_pow 3 (Nat.le_mul_of_pos_right b (by omega))) _) _
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [hcoef, ← add_sum_erase _ _ (mem_range.2 (Nat.lt_succ_of_le hj)), hz]
  simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, dcoef_self]

/-- `h_j = 3^e h'` with `3 ∤ h'` and `3^e ∣ n!`. -/
theorem hcoef_split {n : ℕ} {u : ℤ} {b j : ℕ} (hj : j ≤ n) (hu : ¬ (3 : ℤ) ∣ u)
    (hfac : n ! < 3 ^ b) :
    ∃ e : ℕ, ∃ h' : ℤ, ¬ (3 : ℤ) ∣ h' ∧ hcoef n u b j = 3 ^ e * h' ∧ (3 ^ e : ℤ) ∣ n ! := by
  obtain ⟨z, hz⟩ := hcoef_congr n u b hj
  have hc0 : n ! / j ! ≠ 0 :=
    (Nat.div_pos (Nat.factorial_le hj) (Nat.factorial_pos j)).ne'
  obtain ⟨e, c', hc', hce⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc0 3 (by norm_num)
  have hcn : n ! / j ! ∣ n ! := Nat.div_dvd_of_dvd (Nat.factorial_dvd_factorial hj)
  have hen : 3 ^ e ∣ n ! := (Dvd.intro _ hce.symm).trans hcn
  have he : 3 ^ e ≤ n ! := Nat.le_of_dvd (Nat.factorial_pos n) hen
  have heb : e < b := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (he.trans_lt hfac)
  refine ⟨e, c' * u ^ j + 3 ^ (b - e) * z, ?_, ?_, by exact_mod_cast hen⟩
  · intro h3
    have h2 : (3 : ℤ) ∣ 3 ^ (b - e) * z := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) z
    have h4 : (3 : ℤ) ∣ c' * u ^ j := (dvd_add_left h2).1 h3
    rcases Int.prime_three.dvd_or_dvd h4 with h | h
    · exact hc' (by exact_mod_cast h)
    · exact hu (Int.prime_three.dvd_of_dvd_pow h)
  · have h3b : (3 : ℤ) ^ b = 3 ^ e * 3 ^ (b - e) := by
      rw [← pow_add, Nat.add_sub_cancel' heb.le]
    rw [hz, hce, h3b]
    push_cast
    ring

/-- **The phase polynomial.** -/
theorem phase_poly {t b n : ℕ} (htb : t ≤ b * (n + 1)) (u A : ℤ) (w : ℕ) :
    e3 t (A * (1 + u * 3 ^ b) ^ w) =
      ex (((A * Mcoef n (u * 3 ^ b) 0 : ℤ) : ℝ) / ((n ! * 3 ^ t : ℕ) : ℝ)) *
        ex (∑ i : Fin n, ((A * Mcoef n (u * 3 ^ b) (i.1 + 1) : ℤ) : ℝ) /
          ((n ! * 3 ^ t : ℕ) : ℝ) * (w : ℝ) ^ (i.1 + 1)) := by
  have hv : (3 : ℤ) ^ t ∣ (u * 3 ^ b) ^ (n + 1) := by
    rw [mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow 3 htb) _
  obtain ⟨c, hc⟩ := binom_trunc (u * 3 ^ b) hv w
  rw [hc, mul_add, show A * (3 ^ t * c) = 3 ^ t * (A * c) by ring, e3_add_pow_mul, e3_eq_ex,
    ← ex_add]
  congr 1
  set Sg : ℤ := ∑ i ∈ range (n + 1), (u * 3 ^ b) ^ i * (w.choose i : ℤ)
  have key := fact_mul_trunc n (u * 3 ^ b) w
  rw [sum_range_succ' (fun j => Mcoef n (u * 3 ^ b) j * (w : ℤ) ^ j), ← Fin.sum_univ_eq_sum_range
    (fun j => Mcoef n (u * 3 ^ b) (j + 1) * (w : ℤ) ^ (j + 1)) n] at key
  have keyR : (n ! : ℝ) * (Sg : ℝ) = ∑ i : Fin n, (Mcoef n (u * 3 ^ b) (i.1 + 1) : ℝ) *
      (w : ℝ) ^ (i.1 + 1) + (Mcoef n (u * 3 ^ b) 0 : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) key
    simp only [Sg]
    push_cast at this ⊢
    simpa using this
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h3 : (3 : ℝ) ^ t ≠ 0 := by positivity
  have e : ((A * Mcoef n (u * 3 ^ b) 0 : ℤ) : ℝ) / ((n ! * 3 ^ t : ℕ) : ℝ) +
      ∑ i : Fin n, ((A * Mcoef n (u * 3 ^ b) (i.1 + 1) : ℤ) : ℝ) / ((n ! * 3 ^ t : ℕ) : ℝ) *
        (w : ℝ) ^ (i.1 + 1) =
      (A : ℝ) / ((n ! : ℝ) * 3 ^ t) * (∑ i : Fin n, (Mcoef n (u * 3 ^ b) (i.1 + 1) : ℝ) *
        (w : ℝ) ^ (i.1 + 1) + (Mcoef n (u * 3 ^ b) 0 : ℝ)) := by
    rw [mul_add, mul_sum]
    push_cast
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  rw [e, ← keyR]
  push_cast
  field_simp

/-- A reduced representation `N / D = a / Q` with `a * D = N * Q`. -/
theorem exists_reduced (N : ℤ) {D : ℕ} (hD : 0 < D) :
    ∃ a : ℤ, ∃ Q : ℕ, 0 < Q ∧ IsCoprime a (Q : ℤ) ∧ a * D = N * Q := by
  set q : ℚ := N / D
  refine ⟨q.num, q.den, q.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.Coprime] using q.reduced
  · have h := Rat.num_div_den q
    have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [div_eq_iff hq] at h
    have : (q.num : ℚ) * D = N * q.den := by
      rw [h]
      simp only [q]
      field_simp
    exact_mod_cast this

/-- **Denominator bounds**, by cross-multiplication. -/
theorem denom_bounds {A a h' : ℤ} {n b t j e Q : ℕ} (hA : ¬ (3 : ℤ) ∣ A) (hh' : ¬ (3 : ℤ) ∣ h')
    (he : (3 ^ e : ℤ) ∣ n !) (hbj : b * j ≤ t) (hcop : IsCoprime a (Q : ℤ))
    (hrel : a * ((n ! * 3 ^ t : ℕ) : ℤ) = A * (3 ^ (b * j) * (3 ^ e * h')) * Q) :
    (3 : ℤ) ^ (t - b * j) ∣ Q ∧ Q * 3 ^ (b * j) ≤ n ! * 3 ^ t := by
  obtain ⟨m, hm⟩ := he
  have ht : (3 : ℤ) ^ t = 3 ^ (b * j) * 3 ^ (t - b * j) := by
    rw [← pow_add, Nat.add_sub_cancel' hbj]
  push_cast at hrel
  rw [hm, ht] at hrel
  have h0 : (3 : ℤ) ^ (b * j) * 3 ^ e ≠ 0 := by positivity
  have hcan : a * m * 3 ^ (t - b * j) = (A * h') * Q := by
    apply mul_left_cancel₀ h0
    linear_combination hrel
  constructor
  · have hc3 : IsCoprime (3 : ℤ) (A * h') := by
      rw [Prime.coprime_iff_not_dvd Int.prime_three]
      intro h
      rcases Int.prime_three.dvd_or_dvd h with h | h
      exacts [hA h, hh' h]
    exact (hc3.pow_left).dvd_of_dvd_mul_left ⟨a * m, by rw [← hcan]; ring⟩
  · have hdvd : (Q : ℤ) ∣ a * (3 ^ e * m * 3 ^ (t - b * j)) := by
      refine ⟨A * h' * 3 ^ e, ?_⟩
      linear_combination 3 ^ e * hcan
    have hQ : (Q : ℤ) ∣ 3 ^ e * m * 3 ^ (t - b * j) := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hpos : (0 : ℤ) < 3 ^ e * m * 3 ^ (t - b * j) := by
      have hn : (0 : ℤ) < n ! := by exact_mod_cast Nat.factorial_pos n
      rw [hm] at hn
      have : (0 : ℤ) < m := by
        by_contra hneg
        push Not at hneg
        nlinarith [pow_pos (show (0 : ℤ) < 3 by norm_num) e]
      positivity
    have hle := Int.le_of_dvd hpos hQ
    have : ((Q * 3 ^ (b * j) : ℕ) : ℤ) ≤ ((n ! * 3 ^ t : ℕ) : ℤ) := by
      push_cast
      rw [hm, ht]
      nlinarith [pow_pos (show (0 : ℤ) < 3 by norm_num) (b * j)]
    exact_mod_cast this

/-- The coefficient `ξ_j = A M_j / (n! 3^t)` for `j = i + 1`. -/
noncomputable def xiD (n b t : ℕ) (u A : ℤ) (i : Fin n) : ℝ :=
  ((A * Mcoef n (u * 3 ^ b) (i.1 + 1) : ℤ) : ℝ) / ((n ! * 3 ^ t : ℕ) : ℝ)

/-- **(5).** Each `ξ_j` is `a_j / Q_j` in lowest terms with `X^(n-j) ≤ Q_j ≤ X^(n-j+2)`. -/
theorem xiD_reduced {n b t : ℕ} (hbn : b * n < t) (htb : t ≤ b * (n + 1)) (hfac : n ! < 3 ^ b)
    {u A : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (hA : ¬ (3 : ℤ) ∣ A) (i : Fin n) :
    ∃ a : ℤ, ∃ Q : ℕ, 0 < Q ∧ IsCoprime a (Q : ℤ) ∧ xiD n b t u A i = a / Q ∧
      (3 ^ b) ^ (n - (i.1 + 1)) ≤ Q ∧ Q ≤ (3 ^ b) ^ (n - (i.1 + 1) + 2) := by
  have hj : i.1 + 1 ≤ n := i.2
  obtain ⟨e, h', hh', hsplit, he⟩ := hcoef_split hj hu hfac
  have hD : 0 < n ! * 3 ^ t := by positivity
  obtain ⟨a, Q, hQ, hcop, hrel⟩ := exists_reduced (A * Mcoef n (u * 3 ^ b) (i.1 + 1)) hD
  have hbj : b * (i.1 + 1) ≤ t := by nlinarith
  rw [Mcoef_eq, hsplit] at hrel
  obtain ⟨hlo, hup⟩ := denom_bounds hA hh' he hbj hcop (by rw [hrel])
  refine ⟨a, Q, hQ, hcop, ?_, ?_, ?_⟩
  · have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hD' : ((n ! * 3 ^ t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [xiD, Mcoef_eq, hsplit, div_eq_div_iff hD' hQ']
    have := congrArg (fun z : ℤ => (z : ℝ)) hrel
    push_cast at this ⊢
    linarith
  · have h1 : 3 ^ (t - b * (i.1 + 1)) ≤ Q :=
      Nat.le_of_dvd hQ (by exact_mod_cast hlo)
    calc (3 ^ b) ^ (n - (i.1 + 1)) = 3 ^ (b * (n - (i.1 + 1))) := by rw [← pow_mul]
      _ ≤ 3 ^ (t - b * (i.1 + 1)) := Nat.pow_le_pow_right (by norm_num) (by
          rw [Nat.mul_sub]
          omega)
      _ ≤ Q := h1
  · have h2 : n ! * 3 ^ t ≤ 3 ^ (b * (n - (i.1 + 1) + 2)) * 3 ^ (b * (i.1 + 1)) := by
      rw [← pow_add]
      calc n ! * 3 ^ t ≤ 3 ^ b * 3 ^ (b * (n + 1)) :=
            Nat.mul_le_mul hfac.le (Nat.pow_le_pow_right (by norm_num) htb)
        _ = 3 ^ (b * (n - (i.1 + 1) + 2) + b * (i.1 + 1)) := by
            rw [← pow_add]
            congr 1
            have e2 : n - (i.1 + 1) + 2 + (i.1 + 1) = 1 + (n + 1) := by omega
            rw [← mul_add, e2]
            ring
    rw [← pow_mul]
    exact Nat.le_of_mul_le_mul_right (hup.trans h2) (by positivity)

end CollatzPosDens.Level.KorobovProof
