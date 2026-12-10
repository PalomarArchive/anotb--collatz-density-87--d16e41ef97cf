module

public import Level.FormA.VdC

/-!
# Form A at the elementary height, unconditionally

Window length `L = 2·3^ℓ`. Write "saving `c` up to `T`" for
`WinLe t L (2·3^(ℓ+1-c))` at every conductor `2 ≤ t ≤ T`, i.e. `‖S‖ ≤ 3^(1-c) L`.

* Base (`norm_window_le_period`): saving `2^154` up to `ℓ + 2 - 2^154`.
* `winLe_step` (one van der Corput level, `lemmaC` with `j = 2c`, `k = t - 1 - T`): saving `2c`
  up to `T` gives saving `c` up to `T + ℓ + 1 - 2c`, if `2c + 1 ≤ T` and `2c ≤ ℓ`. The
  numeric check is `2L(L + 3^(2c)·2·3^(ℓ+1-2c)) = 32·3^(2ℓ) ≤ 36·3^(2ℓ) = 3^(2c) B^2`.
* `winLe_schedule`: after `i` levels, saving `2^(154-i)` up to `cov i`, where
  `cov i + 2^155 + 2^154 = ℓ + 2 + i(ℓ+1) + 2^(155-i)`.
* At `i = 145`: saving `512`, i.e. `δ = 3^(-511)`, at every conductor up to `q* + s - 1`
  for `ℓ = s = 2^155`. The criterion `(3δ)^(s-2) < L/(6·3^q)` reduces to
  `q + 2 ≤ 510 (s - 2)`.
* `formA_elementary : FormA (2^(2^156 - 2)) (2^320)` and
  `density_unconditional`: density `1 / 2^2^2^156`, with no hypotheses.

No completion bound (Korobov's Lemma 2) is used: the trivial full-period
bound is enough for the base level, at the cost of `ℓ/2` conductors of coverage (the margin
is about `5ℓ`).

The tower powers `3^(2^155)` and `2^(2^156 - 2)` are compared only in `elem_height`, through a
lemma in a variable `y = 2^151`.
-/

@[expose] public section

open Finset Real

namespace CollatzPosDens.Level.DesignP

/-- **One van der Corput level.** Saving `2c` up to `T` gives saving `c` up to
`T + ℓ + 1 - 2c`. -/
theorem winLe_step {ℓ T c t : ℕ} (hT : 2 * c + 1 ≤ T) (hcℓ : 2 * c ≤ ℓ)
    (hIH : ∀ t', 2 ≤ t' → t' ≤ T → WinLe t' (2 * 3 ^ ℓ) (2 * 3 ^ (ℓ + 1 - 2 * c)))
    (ht2 : 2 ≤ t) (ht : t + 2 * c ≤ T + ℓ + 1) :
    WinLe t (2 * 3 ^ ℓ) (2 * 3 ^ (ℓ + 1 - c)) := by
  by_cases htT : t ≤ T
  · refine (hIH t ht2 htT).mono ?_
    have : (3 : ℝ) ^ (ℓ + 1 - 2 * c) ≤ 3 ^ (ℓ + 1 - c) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine lemmaC (k := t - 1 - T) (j := 2 * c) (B' := 2 * 3 ^ (ℓ + 1 - 2 * c)) (by omega) ?_
    (by positivity) (by positivity) ?_ ?_
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have e1 : (3 : ℝ) ^ (2 * c) * 3 ^ (ℓ + 1 - 2 * c) = 3 * 3 ^ ℓ := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have e2 : (3 : ℝ) ^ (2 * c) * (3 ^ (ℓ + 1 - c)) ^ 2 = 9 * (3 ^ ℓ) ^ 2 := by
      rw [← pow_mul, ← pow_add, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    have hX : (0 : ℝ) ≤ (3 ^ ℓ) ^ 2 := by positivity
    push_cast
    calc 2 * (2 * (3 : ℝ) ^ ℓ) * (2 * 3 ^ ℓ + 3 ^ (2 * c) * (2 * 3 ^ (ℓ + 1 - 2 * c)))
        = 4 * 3 ^ ℓ * (2 * 3 ^ ℓ + 2 * (3 ^ (2 * c) * 3 ^ (ℓ + 1 - 2 * c))) := by ring
      _ = 32 * (3 ^ ℓ) ^ 2 := by rw [e1]; ring
      _ ≤ 36 * (3 ^ ℓ) ^ 2 := by linarith
      _ = 4 * (3 ^ (2 * c) * (3 ^ (ℓ + 1 - c)) ^ 2) := by rw [e2]; ring
      _ = 3 ^ (2 * c) * (2 * 3 ^ (ℓ + 1 - c)) ^ 2 := by ring
  · intro t' h1 h2
    exact hIH t' h1 (by omega)

/-- **The schedule.** After `i ≤ 153` levels: saving `2^(154-i)` at every conductor `t ≥ 2`
with `t + 2^155 + 2^154 ≤ ℓ + 2 + i(ℓ+1) + 2^(155-i)`. -/
theorem winLe_schedule {ℓ : ℕ} (hℓ : 2 ^ 155 ≤ ℓ + 1) (i : ℕ) (hi : i ≤ 153) :
    ∀ t, 2 ≤ t → t + 2 ^ 155 + 2 ^ 154 ≤ ℓ + 2 + i * (ℓ + 1) + 2 ^ (155 - i) →
      WinLe t (2 * 3 ^ ℓ) (2 * 3 ^ (ℓ + 1 - 2 ^ (154 - i))) := by
  have h55 : (2 : ℕ) ^ 155 = 2 * 2 ^ 154 := by norm_num
  induction i with
  | zero =>
    intro t ht2 ht a ha x₀ n _
    refine (norm_window_le_period ht2 ha x₀ n).trans ?_
    simp only [Nat.sub_zero, zero_mul, add_zero] at ht ⊢
    have h : t - 1 ≤ ℓ + 1 - 2 ^ 154 := by
      generalize (2 : ℕ) ^ 155 = Z at ht h55
      generalize (2 : ℕ) ^ 154 = Y at ht h55 ⊢
      omega
    have : (3 : ℝ) ^ (t - 1) ≤ 3 ^ (ℓ + 1 - 2 ^ 154) := pow_le_pow_right₀ (by norm_num) h
    linarith
  | succ i ih =>
    intro t ht2 ht
    have hy1 : (2 : ℕ) ^ (154 - i) = 2 * 2 ^ (153 - i) := by
      rw [← pow_succ']
      congr 1
      omega
    have hy2 : (2 : ℕ) ^ (155 - i) = 2 * 2 ^ (154 - i) := by
      rw [← pow_succ']
      congr 1
      omega
    have hyle : 2 ^ (154 - i) ≤ 2 ^ 154 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hP : (i + 1) * (ℓ + 1) = i * (ℓ + 1) + (ℓ + 1) := by ring
    have hcase : (i = 0 ∧ i * (ℓ + 1) = 0 ∧ 2 ^ (155 - i) = 2 ^ 155) ∨ ℓ + 1 ≤ i * (ℓ + 1) := by
      rcases Nat.eq_zero_or_pos i with h | h
      · left
        subst h
        simp
      · right
        exact Nat.le_mul_of_pos_left _ h
    rw [show 154 - (i + 1) = 153 - i by omega]
    rw [show 155 - (i + 1) = 154 - i by omega] at ht
    have ih' := ih (by omega)
    refine winLe_step (T := ℓ + 2 + i * (ℓ + 1) + 2 ^ (155 - i) - 2 ^ 155 - 2 ^ 154)
      (c := 2 ^ (153 - i)) ?_ ?_ ?_ ht2 ?_
    · generalize (2 : ℕ) ^ (155 - i) = A at hy2 hcase ⊢
      generalize (2 : ℕ) ^ (154 - i) = B at hy1 hy2 hyle
      generalize (2 : ℕ) ^ (153 - i) = C at hy1 ⊢
      generalize (2 : ℕ) ^ 155 = Z at hℓ h55 hcase ⊢
      generalize (2 : ℕ) ^ 154 = Y at h55 hyle ⊢
      generalize i * (ℓ + 1) = P at hcase ⊢
      omega
    · generalize (2 : ℕ) ^ (154 - i) = B at hy1 hyle
      generalize (2 : ℕ) ^ (153 - i) = C at hy1 ⊢
      generalize (2 : ℕ) ^ 155 = Z at hℓ h55
      generalize (2 : ℕ) ^ 154 = Y at h55 hyle
      omega
    · intro t' h1 h2
      rw [← hy1]
      refine ih' t' h1 ?_
      generalize (2 : ℕ) ^ (155 - i) = A at hy2 hcase h2 ⊢
      generalize (2 : ℕ) ^ (154 - i) = B at hy1 hy2 hyle
      generalize (2 : ℕ) ^ 155 = Z at hℓ h55 hcase h2 ⊢
      generalize (2 : ℕ) ^ 154 = Y at h55 hyle h2 ⊢
      generalize i * (ℓ + 1) = P at hcase h2 ⊢
      omega
    · rw [hP] at ht
      generalize (2 : ℕ) ^ (155 - i) = A at hy2 hcase ⊢
      generalize (2 : ℕ) ^ (154 - i) = B at hy1 hy2 hyle ht
      generalize (2 : ℕ) ^ (153 - i) = C at hy1 ⊢
      generalize (2 : ℕ) ^ 155 = Z at hℓ h55 hcase ht ⊢
      generalize (2 : ℕ) ^ 154 = Y at h55 hyle ht ⊢
      generalize i * (ℓ + 1) = P at hcase ht ⊢
      omega

/-- **Block bound `δ = 3^(-511)`** at every conductor `2 ≤ t ≤ T`, for
`T + 2^155 + 2^154 ≤ ℓ + 2 + 145 (ℓ + 1) + 1024`. -/
theorem elem_windowBound {ℓ T t : ℕ} (hℓ : 2 ^ 155 ≤ ℓ + 1)
    (hT : T + 2 ^ 155 + 2 ^ 154 ≤ ℓ + 2 + 145 * (ℓ + 1) + 1024) (ht : 2 ≤ t) (htT : t ≤ T) :
    WindowBound t (2 * 3 ^ ℓ) (1 / 3 ^ 511) := by
  apply WinLe.windowBound
  have h := winLe_schedule hℓ 145 (by norm_num) t ht (by
    rw [show 155 - 145 = 10 by norm_num, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    omega)
  rw [show (2 : ℕ) ^ (154 - 145) = 512 by norm_num] at h
  refine h.mono (le_of_eq ?_)
  have h511 : 511 ≤ ℓ := by
    have : (512 : ℕ) ≤ 2 ^ 155 := by norm_num
    omega
  have e : (3 : ℝ) ^ ℓ = 3 ^ (ℓ + 1 - 512) * 3 ^ 511 := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [e]
  field_simp
  rw [show ℓ + 1 - 512 = ℓ - 511 by omega]

/-- **Criterion.** `(3 · 3^(-511))^(s-2) < L / (6·3^q)` from `q + 2 ≤ 510 (s - 2)`. -/
theorem elem_crit {ℓ q s : ℕ} (hs : q + 2 ≤ 510 * (s - 2)) :
    (3 * (1 / 3 ^ 511 : ℝ)) ^ (s - 2) < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
  have h3 : (3 * (1 / 3 ^ 511 : ℝ)) = 1 / 3 ^ 510 := by
    rw [show (3 : ℝ) ^ 511 = 3 * 3 ^ 510 from pow_succ' 3 510]
    field_simp
  calc (3 * (1 / 3 ^ 511 : ℝ)) ^ (s - 2) = 1 / 3 ^ (510 * (s - 2)) := by
        rw [h3, div_pow, one_pow, ← pow_mul]
    _ ≤ 1 / 3 ^ (q + 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hs)
    _ < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add]
        have h1 : (1 : ℝ) ≤ 3 ^ ℓ := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℝ) < 3 ^ q := by positivity
        push_cast
        nlinarith

/-- **Form A, elementary route, general parameters.** -/
theorem formA_elementary_of {ℓ s H : ℕ} (hℓ : 2 ^ 155 ≤ ℓ + 1) (hs3 : 3 ≤ s)
    (hcov : conductor + s - 1 + 2 ^ 155 + 2 ^ 154 ≤ ℓ + 2 + 145 * (ℓ + 1) + 1024)
    (hcrit : conductor + 2 ≤ 510 * (s - 2)) (hℓQ : ℓ ≤ conductor + s - 1)
    (hH : (s + 1) * (2 * 3 ^ ℓ) ≤ H) (hR : s ≤ 2 ^ 320) (hlow : 16544 < s) :
    FormA H (2 ^ 320) := by
  have hℓ1 : 1 ≤ ℓ := by
    have : (2 : ℕ) ≤ 2 ^ 155 := by norm_num
    omega
  refine formA_of_windowBound (L := 2 * 3 ^ ℓ) (δ := 1 / 3 ^ 511) hs3 ?_ ?_ (by positivity) ?_
    (elem_crit hcrit) hH hR ?_
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact ⟨3 ^ m, by ring⟩
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hℓQ)
  · intro t ht1 ht2
    exact elem_windowBound hℓ hcov (by omega) ht2
  · have h3 : 3 ≤ 3 ^ ℓ := Nat.le_self_pow (by omega) 3
    have := Nat.mul_le_mul_left s h3
    nlinarith

/-- The height inequality with `y = 2^151` as a variable: for `27 ≤ y`,
`(2^155 + 1) · 2 · 3^(16 y) ≤ 2^(32 y - 2)`, via `3^16 < 2^26`. -/
theorem elem_height_of {y : ℕ} (hy : 27 ≤ y) :
    (2 ^ 155 + 1) * (2 * 3 ^ (16 * y)) ≤ 2 ^ (32 * y - 2) := by
  have h1 : (3 : ℕ) ^ (16 * y) ≤ 2 ^ (26 * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) y
  have h2 : (2 : ℕ) ^ 155 + 1 ≤ 2 ^ 156 := by norm_num
  calc (2 ^ 155 + 1) * (2 * 3 ^ (16 * y)) ≤ 2 ^ 156 * (2 * 2 ^ (26 * y)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_left 2 h1)
    _ = 2 ^ (157 + 26 * y) := by rw [pow_add]; ring
    _ ≤ 2 ^ (32 * y - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(2^155 + 1) · 2 · 3^(2^155) ≤ 2^(2^156 - 2)`, with no tower power evaluated. -/
theorem elem_height : (2 ^ 155 + 1) * (2 * 3 ^ 2 ^ 155) ≤ 2 ^ (2 ^ 156 - 2) := by
  have h155 : (2 : ℕ) ^ 155 = 16 * 2 ^ 151 := by norm_num
  have h156 : (2 : ℕ) ^ 156 = 32 * 2 ^ 151 := by norm_num
  have h := elem_height_of (y := 2 ^ 151) (by norm_num)
  rw [← h155, ← h156] at h
  exact h

set_option exponentiation.threshold 512 in
/-- **Form A at the elementary height** (`ℓ = s = 2^155`), unconditional. -/
theorem formA_elementary : FormA (2 ^ (2 ^ 156 - 2)) (2 ^ 320) :=
  formA_elementary_of (ℓ := 2 ^ 155) (s := 2 ^ 155) (by norm_num) (by norm_num)
    (by norm_num [conductor_value]) (by norm_num [conductor_value])
    (by norm_num [conductor_value]) elem_height
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)

/-- The two exponent inequalities at `H = 2^(2^156 - 2)`, `e = 2^156`. -/
theorem elem_exponent_bounds :
    5 + 2 ^ 352 + 2 ^ (2 ^ 156 - 2) ≤ 2 ^ 2 ^ 156 ∧
      212 + 3 * 2 ^ (2 ^ 156 - 2) ≤ 2 ^ 2 ^ 156 := by
  have h := exponent_bounds_of_le (a := 2 ^ 156 - 2) (by norm_num)
  rwa [show 2 ^ 156 - 2 + 2 = 2 ^ 156 by norm_num] at h

/-- **Density `1 / 2^2^2^156`, unconditional.** For every `N`, `⌊N / 2^2^2^156⌋` is at most
the number of odd `n < N` that reach `1` within `⌊10.46 log n⌋` Collatz steps and
`⌊3.4881 log n⌋` Syracuse steps. -/
theorem density_unconditional (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 156 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have h := density_of_formA (e := 2 ^ 156) formA_elementary stepBound_le_covExp
    elem_exponent_bounds.1 elem_exponent_bounds.2 N
  rw [levelDensityOf] at h
  exact h

/-- **Ordinary clock alone**, density `1 / 2^2^2^156`: the shape of the Challenge's
`positive_density_collatz_reaches_one`. -/
theorem density_unconditional_collatz (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 156 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} := by
  refine (density_unconditional N).trans (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1⟩

end CollatzPosDens.Level.DesignP
