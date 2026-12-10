module

public import Level.FixedTime.Final
public import Level.FormA.Korobov

/-!
# Fixed binary time: density `1 / 2^2^2^90`, conditional on Korobov's Theorem 4

The elementary seed of `Level/FixedTime/Final.lean` is replaced by the Korobov window bounds of
`Level/FormA/Korobov.lean`, at the row B conductor `rowB.q ≈ 2^121.58`.

* `korDelta_le_inv81`, `korobov_crit_window`: the single-window criterion. If
  `15·10^6 T^2 ≤ ℓ^3` then `korDelta (2·3^ℓ) T ≤ 1/81`, so `3δ ≤ 3^(-3)`; with
  `q + 2 ≤ 3 (s - 2)` this gives `(3δ)^(s-2) ≤ 3^(-(q+2)) < L / (6·3^q)`. The existing
  `korobov_crit` (`39·10^6 T^2 ≤ ℓ^3`, `3δ ≤ 3^(-11)`) reaches only `2^2^2^91` at this conductor.
* `formAq_korobov_of`: `formA_korobov_of` with the conductor `q` and step bound `R` general.
* `formAq_rowB_korobov`: `FormAq rowB.q (2^(2^90 - 2)) (2^320)` from `KorobovThm4Base2`, with
  `ℓ = 5·2^87`, `L = 2·3^ℓ`, `s = 2^120`, `T = rowB.q + s`.
* `density_of_korobov_90`, `density_of_korobov_90_collatz`: the challenge counts at density
  `1 / 2^2^2^90`, assuming `KorobovThm4Base2`.

The clock constant `c = 2^352` and step bound `2^320` are those of `density_unconditional_116`;
the tower powers `3^(5·2^87)` and `2^(2^90 - 2)` are only compared through `height_90_of`, a
lemma in a variable `y = 2^83`.
-/

@[expose] public section

open Finset Real

namespace CollatzPosDens.Level.FixedTime

open DesignP

/-- **Single window bound.** If `15·10^6 T^2 ≤ ℓ^3` then `korDelta (2·3^ℓ) T ≤ 1/81`: the
saving `γ (log L)^3 / (T log 3)^2` is at least `5 log 3`. -/
theorem korDelta_le_inv81 {ℓ T : ℕ} (hT0 : 0 < T) (hA : 15 * 10 ^ 6 * T ^ 2 ≤ ℓ ^ 3) :
    korDelta (2 * 3 ^ ℓ) T ≤ 1 / 81 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set X := Real.log ((2 * 3 ^ ℓ : ℕ) : ℝ) with hXdef
  have hXlo : (ℓ : ℝ) * Real.log 3 ≤ X := log_window_ge ℓ
  have hT : (0 : ℝ) < T := by exact_mod_cast hT0
  have hA' : 5 * Real.log 3 ≤ korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hc : (15 * 10 ^ 6 * (T : ℝ) ^ 2) ≤ (ℓ : ℝ) ^ 3 := by exact_mod_cast hA
    have hX3 : ((ℓ : ℝ) * Real.log 3) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hXlo 3
    have hγ : korobovGamma = 1 / (3 * 10 ^ 6) := rfl
    rw [hγ]
    calc 5 * Real.log 3 * ((T : ℝ) * Real.log 3) ^ 2
        = (15 * 10 ^ 6 * (T : ℝ) ^ 2) * Real.log 3 ^ 3 / (3 * 10 ^ 6) := by ring
      _ ≤ (ℓ : ℝ) ^ 3 * Real.log 3 ^ 3 / (3 * 10 ^ 6) := by gcongr
      _ = 1 / (3 * 10 ^ 6) * ((ℓ : ℝ) * Real.log 3) ^ 3 := by ring
      _ ≤ 1 / (3 * 10 ^ 6) * X ^ 3 := by gcongr
  have hE : Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) ≤ 1 / 3 ^ 5 := by
    calc _ ≤ Real.exp (-(5 * Real.log 3)) := Real.exp_le_exp.2 (neg_le_neg hA')
      _ = 1 / 3 ^ 5 := by
        rw [Real.exp_neg, show (5 : ℝ) * Real.log 3 = ((5 : ℕ) : ℝ) * Real.log 3 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
  have hδ : korDelta (2 * 3 ^ ℓ) T =
      3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) := rfl
  rw [hδ]
  calc 3 * Real.exp (-(korobovGamma * X ^ 3 / (T * Real.log 3) ^ 2)) ≤ 3 * (1 / 3 ^ 5) := by
        gcongr
    _ = 1 / 81 := by norm_num

/-- **Single-window criterion.** If `15·10^6 T^2 ≤ ℓ^3` and `q + 2 ≤ 3 (s - 2)` then
`(3 δ)^(s-2) < L / (6·3^q)` for `δ = korDelta L T`, `L = 2·3^ℓ`. A sharper sufficient test than
`korobov_crit`, which asks for `39·10^6 T^2 ≤ ℓ^3`. -/
theorem korobov_crit_window {ℓ q s T : ℕ} (hT0 : 0 < T) (hA : 15 * 10 ^ 6 * T ^ 2 ≤ ℓ ^ 3)
    (hs : q + 2 ≤ 3 * (s - 2)) :
    (3 * korDelta (2 * 3 ^ ℓ) T) ^ (s - 2) < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
  have h3δ : 3 * korDelta (2 * 3 ^ ℓ) T ≤ 1 / 3 ^ 3 := by
    have := korDelta_le_inv81 hT0 hA
    calc 3 * korDelta (2 * 3 ^ ℓ) T ≤ 3 * (1 / 81) := by gcongr
      _ = 1 / 3 ^ 3 := by norm_num
  have h0 : 0 ≤ 3 * korDelta (2 * 3 ^ ℓ) T := mul_nonneg (by norm_num) (korDelta_nonneg _ _)
  calc (3 * korDelta (2 * 3 ^ ℓ) T) ^ (s - 2) ≤ (1 / 3 ^ 3 : ℝ) ^ (s - 2) :=
        pow_le_pow_left₀ h0 h3δ _
    _ = 1 / 3 ^ (3 * (s - 2)) := by rw [div_pow, one_pow, ← pow_mul]
    _ ≤ 1 / 3 ^ (q + 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hs)
    _ < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add]
        have h1 : (1 : ℝ) ≤ 3 ^ ℓ := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℝ) < 3 ^ q := by positivity
        push_cast
        nlinarith

/-- **Form A at conductor `q` from Theorem 4**, with the single-window criterion
(`formA_korobov_of` with `conductor` and `2^320` replaced by `q` and `R`). -/
theorem formAq_korobov_of (hK : KorobovThm4Base2) {q ℓ s H R : ℕ} (hℓ : 20 ≤ ℓ) (hs3 : 3 ≤ s)
    (hT : 18 * (ℓ + 1) ^ 2 ≤ (q + s) ^ 2) (hA : 15 * 10 ^ 6 * (q + s) ^ 2 ≤ ℓ ^ 3)
    (hs : q + 2 ≤ 3 * (s - 2)) (hℓQ : ℓ ≤ q + s - 1)
    (hH : (s + 1) * (2 * 3 ^ ℓ) ≤ H) (hR : s ≤ R) (hlow : 16544 < s) : FormAq q H R := by
  refine formAq_of_windowBound (L := 2 * 3 ^ ℓ) (δ := korDelta (2 * 3 ^ ℓ) (q + s)) hs3
    ?_ ?_ (korDelta_nonneg _ _) ?_ (korobov_crit_window (by omega) hA hs) hH hR ?_
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact ⟨3 ^ m, by ring⟩
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hℓQ)
  · intro t ht1 ht2
    exact windowBound_korDelta hK hℓ hT (by omega) (by omega)
  · have h3 : 3 ≤ 3 ^ ℓ := Nat.le_self_pow (by omega) 3
    have := Nat.mul_le_mul_left s h3
    nlinarith

/-- The height inequality with `y = 2^83` as a variable: for `124 ≤ y`,
`(2^120 + 1) · 2 · 3^(80 y) ≤ 2^(128 y - 2)`, via `3^80 < 2^127`. -/
theorem height_90_of {y : ℕ} (hy : 124 ≤ y) :
    (2 ^ 120 + 1) * (2 * 3 ^ (80 * y)) ≤ 2 ^ (128 * y - 2) := by
  have h1 : (3 : ℕ) ^ (80 * y) ≤ 2 ^ (127 * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) y
  have h2 : (2 : ℕ) ^ 120 + 1 ≤ 2 ^ 121 := by norm_num
  calc (2 ^ 120 + 1) * (2 * 3 ^ (80 * y)) ≤ 2 ^ 121 * (2 * 2 ^ (127 * y)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_left 2 h1)
    _ = 2 ^ (122 + 127 * y) := by rw [pow_add]; ring
    _ ≤ 2 ^ (128 * y - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(2^120 + 1) · 2 · 3^(5·2^87) ≤ 2^(2^90 - 2)`: `height_90_of` at `y = 2^83`, then
`80 · 2^83 = 5·2^87` and `128 · 2^83 = 2^90`. No tower power is evaluated. -/
theorem height_90 : (2 ^ 120 + 1) * (2 * 3 ^ (5 * 2 ^ 87)) ≤ 2 ^ (2 ^ 90 - 2) := by
  have h87 : (5 : ℕ) * 2 ^ 87 = 80 * 2 ^ 83 := by norm_num
  have h90 : (2 : ℕ) ^ 90 = 128 * 2 ^ 83 := by norm_num
  have h := height_90_of (y := 2 ^ 83) (by norm_num)
  rw [← h87, ← h90] at h
  exact h

/-- The two exponent inequalities at `H = 2^(2^90 - 2)`, `e = 2^90`. -/
theorem exponent_bounds_90 :
    5 + 2 ^ 352 + 2 ^ (2 ^ 90 - 2) ≤ 2 ^ 2 ^ 90 ∧ 212 + 3 * 2 ^ (2 ^ 90 - 2) ≤ 2 ^ 2 ^ 90 := by
  have h := exponent_bounds_of_le (a := 2 ^ 90 - 2) (by norm_num)
  rwa [show 2 ^ 90 - 2 + 2 = 2 ^ 90 by norm_num] at h

set_option exponentiation.threshold 512 in
/-- **Seed, row B, from Theorem 4**: Form A at conductor `rowB.q ≈ 2^121.58`, height
`2^(2^90 - 2)` (`ℓ = 5·2^87`, `s = 2^120`). -/
theorem formAq_rowB_korobov (hK : KorobovThm4Base2) :
    FormAq rowB.q (2 ^ (2 ^ 90 - 2)) (2 ^ 320) := by
  refine formAq_korobov_of hK (ℓ := 5 * 2 ^ 87) (s := 2 ^ 120) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ height_90 (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  all_goals (rw [rowB_q]; norm_num)

set_option exponentiation.threshold 512 in
/-- **Density `1 / 2^2^2^90`, conditional on Korobov's Theorem 4.** For every `N`,
`⌊N / 2^2^2^90⌋` is at most the number of odd `n < N` that reach `1` within `⌊10.46 log n⌋`
Collatz steps and `⌊3.4881 log n⌋` Syracuse steps. -/
theorem density_of_korobov_90 (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  Sched.density_of_formAq (e := 2 ^ 90) (c := 2 ^ 352) rowB_good (formAq_rowB_korobov hK)
    (by exact_mod_cast mkRow_aR_one_le rowB_range) (by exact_mod_cast stepBound_le_clock)
    exponent_bounds_90.1 exponent_bounds_90.2 N

/-- **Ordinary clock alone**, density `1 / 2^2^2^90`, conditional on Korobov's Theorem 4. -/
theorem density_of_korobov_90_collatz (hK : KorobovThm4Base2) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 90 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} := by
  refine (density_of_korobov_90 hK N).trans (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1⟩

end CollatzPosDens.Level.FixedTime
