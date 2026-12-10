module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CollatzPosDens.Definitions
public import CollatzPosDens.Maps.Admissible
public import CollatzPosDens.Maps.InverseOrbit
public import CollatzPosDens.Maps.Offset
public import CollatzPosDens.Maps.SyrPeriodic
public import CollatzPosDens.Maps.Valsum
public import CollatzPosDens.Recipe.Qstar
public import CollatzPosDens.Recipe.TargetExp
public import CollatzPosDens.Seed.GoodSeed
public import CollatzPosDens.Seed.Pullback
public import CollatzPosDens.Recipe.PhQstarValue
public import CollatzPosDens.Transfer.GeometricTotal
public import Mathlib.Tactic.IntervalCases
public import Level.Defs

/-!
# Lemma 3, numeric part

* `inv_1024_le_wordMassOf`: if `2^13 d ≤ (D+1)^2`, the word family `F(d, 2d - D, 2d + D)`
  (length `d`, degree in the window, real offset `≤ 1`) has geometric mass `≥ 1/1024`.
* `chebyshev_tsHalfWidth`, `four_mul_three_pow_le_two_pow_tsDegLo`, `window_mul_le`: the
  parameter facts for `d = 5 q*`, `D = 2^89`.

The mass is treated as an expectation over `d` i.i.d. `Geom(1/2)` letters (`lenExp`, a
`tsum` in `ℝ≥0∞` over the words of length `d`). Chebyshev with the exact moments
`E[deg] = 2d`, `E[deg^2] = 4d^2 + 2d` bounds the degree tail by `2^-12`. The offset is
controlled by `E[√off] ≤ 11` (recursion `√off(a w) ≤ u^a (1 + s √off(w))`, `u ≥ √(1/2)`,
`s ≥ √3`), and Markov on the first-letter decomposition `off(a w) ≤ 1 ↔ off(w) ≤ (2^a-1)/3`
over the letters `a = 9, …, 16` gives `P(off ≤ 1) ≥ 5/4096`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace CollatzPosDens.Level


/-! ## Expectation over the words of a fixed length -/

/-- `E_n[f] = ∑_{|w| = n} 2^-deg(w) f(w)`: the expectation of `f` over `n` i.i.d. `Geom(1/2)`
letters. -/
noncomputable def lenExp (n : ℕ) (f : Word → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w : {w : Word | w.length = n}, (w : Word).massWeight * f w

theorem lenExp_succ (n : ℕ) (f : Word → ℝ≥0∞) :
    lenExp (n + 1) f = ∑' a : ℕ+, 2⁻¹ ^ (a : ℕ) * lenExp n (fun y => f (a :: y)) := by
  unfold lenExp
  rw [Word.tsum_setOf_length_succ n (fun w => w.massWeight * f w)]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [Word.massWeight, Word.valSum_cons, pow_add, mul_assoc]

theorem lenExp_zero (f : Word → ℝ≥0∞) : lenExp 0 f = f [] := by
  unfold lenExp
  rw [tsum_eq_single (⟨[], rfl⟩ : {w : Word | w.length = 0})]
  · simp [Word.massWeight]
  · rintro ⟨w, hw⟩ hne
    exact absurd (Subtype.ext (List.eq_nil_of_length_eq_zero hw)) hne

theorem lenExp_one (n : ℕ) : lenExp n (fun _ => 1) = 1 := by
  have := geomMass_setOf_length_eq n
  rw [geomMass_def] at this
  simpa [lenExp] using this

theorem lenExp_add (n : ℕ) (f g : Word → ℝ≥0∞) :
    lenExp n (fun w => f w + g w) = lenExp n f + lenExp n g := by
  unfold lenExp
  simp only [mul_add]
  exact ENNReal.tsum_add

theorem lenExp_const_mul (n : ℕ) (c : ℝ≥0∞) (f : Word → ℝ≥0∞) :
    lenExp n (fun w => c * f w) = c * lenExp n f := by
  unfold lenExp
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => mul_left_comm _ _ _

theorem lenExp_const (n : ℕ) (c : ℝ≥0∞) : lenExp n (fun _ => c) = c := by
  have h := lenExp_const_mul n c (fun _ => 1)
  simp only [mul_one] at h
  rw [h, lenExp_one, mul_one]

theorem lenExp_mono (n : ℕ) {f g : Word → ℝ≥0∞} (h : ∀ w : Word, w.length = n → f w ≤ g w) :
    lenExp n f ≤ lenExp n g :=
  ENNReal.tsum_le_tsum fun w => mul_le_mul_right (h w w.2) _

/-- The probability `P_n(S)` that `n` i.i.d. `Geom(1/2)` letters form a word of `S`. -/
noncomputable def lenProb (n : ℕ) (S : Set Word) : ℝ≥0∞ := lenExp n (S.indicator 1)

theorem lenProb_le_one (n : ℕ) (S : Set Word) : lenProb n S ≤ 1 := by
  rw [← lenExp_one n]
  refine lenExp_mono n fun w _ => ?_
  by_cases hw : w ∈ S <;> simp [hw]

theorem lenProb_ne_top (n : ℕ) (S : Set Word) : lenProb n S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (lenProb_le_one n S)

theorem lenProb_mono (n : ℕ) {S T : Set Word} (h : ∀ w : Word, w.length = n → w ∈ S → w ∈ T) :
    lenProb n S ≤ lenProb n T := by
  refine lenExp_mono n fun w hw => ?_
  by_cases hS : w ∈ S
  · simp [hS, h w hw hS]
  · simp [hS]

theorem lenProb_le_add (n : ℕ) (S T U : Set Word)
    (h : ∀ w : Word, w.length = n → w ∈ S → w ∈ T ∨ w ∈ U) :
    lenProb n S ≤ lenProb n T + lenProb n U := by
  unfold lenProb
  rw [← lenExp_add]
  refine lenExp_mono n fun w hw => ?_
  by_cases hS : w ∈ S
  · rcases h w hw hS with hT | hU
    · simp [hS, hT]
    · simp [hS, hU]
  · simp [hS]

theorem lenProb_add_compl (n : ℕ) (S : Set Word) : lenProb n S + lenProb n Sᶜ = 1 := by
  unfold lenProb
  rw [← lenExp_add, ← lenExp_one n]
  unfold lenExp
  refine tsum_congr fun w => ?_
  by_cases hS : (w : Word) ∈ S <;> simp [hS]

theorem lenProb_succ (n : ℕ) (S : Set Word) :
    lenProb (n + 1) S = ∑' a : ℕ+, 2⁻¹ ^ (a : ℕ) * lenProb n {y | a :: y ∈ S} := by
  unfold lenProb
  rw [lenExp_succ]
  rfl

/-! ## Letter moments -/

theorem tsum_nat_mul_two_inv_pow : ∑' n : ℕ, (n : ℝ) * (2⁻¹ : ℝ) ^ n = 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)]
  norm_num

theorem tsum_nat_sq_mul_two_inv_pow : ∑' n : ℕ, (n : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ n = 6 := by
  have hr : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * (2⁻¹ : ℝ) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs0 : Summable (fun n : ℕ => (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hs2.tsum_eq_zero_add
  have e : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ (n + 1) =
      2⁻¹ * ((n : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ n) + (2⁻¹ * 2) * ((n : ℝ) * (2⁻¹ : ℝ) ^ n) +
        2⁻¹ * (2⁻¹ : ℝ) ^ n := by
    intro n; push_cast; ring
  simp only [e] at h
  rw [((hs2.mul_left _).add (hs1.mul_left _)).tsum_add (hs0.mul_left _),
    (hs2.mul_left _).tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_nat_mul_two_inv_pow, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith

/-- Transfer of a real letter moment to `ℝ≥0∞` over `ℕ+`. -/
theorem tsum_pnat_two_inv_pow_mul_pow {k : ℕ} (hk : k ≠ 0) {S : ℝ}
    (hS : ∑' n : ℕ, (n : ℝ) ^ k * (2⁻¹ : ℝ) ^ n = S) :
    ∑' a : ℕ+, (2⁻¹ : ℝ≥0∞) ^ (a : ℕ) * ((a : ℕ) : ℝ≥0∞) ^ k = ENNReal.ofReal S := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ k * (2⁻¹ : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  rw [← hS, hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow hk, zero_mul, zero_add]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((summable_nat_add_iff 1).2 hs),
    tsum_pnat_eq_tsum_succ (f := fun n => (2⁻¹ : ℝ≥0∞) ^ n * (n : ℝ≥0∞) ^ k)]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, mul_comm]

theorem tsum_letter_moment1 :
    ∑' a : ℕ+, (2⁻¹ : ℝ≥0∞) ^ (a : ℕ) * ((a : ℕ) : ℝ≥0∞) = 2 := by
  have := tsum_pnat_two_inv_pow_mul_pow (k := 1) one_ne_zero
    (by simpa using tsum_nat_mul_two_inv_pow)
  simpa using this

theorem tsum_letter_moment2 :
    ∑' a : ℕ+, (2⁻¹ : ℝ≥0∞) ^ (a : ℕ) * ((a : ℕ) : ℝ≥0∞) ^ 2 = 6 := by
  rw [tsum_pnat_two_inv_pow_mul_pow two_ne_zero tsum_nat_sq_mul_two_inv_pow]
  simp

/-! ## Degree moments and Chebyshev -/

theorem lenExp_valSum (n : ℕ) : lenExp n (fun w => (Word.valSum w : ℝ≥0∞)) = 2 * n := by
  induction n with
  | zero => simp [lenExp_zero]
  | succ n ih =>
    rw [lenExp_succ]
    have h : ∀ a : ℕ+, lenExp n (fun y => (Word.valSum (a :: y) : ℝ≥0∞)) =
        ((a : ℕ) : ℝ≥0∞) + 2 * n := by
      intro a
      simp only [Word.valSum_cons, Nat.cast_add]
      rw [lenExp_add n (fun _ => ((a : ℕ) : ℝ≥0∞)), lenExp_const, ih]
    simp only [h, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_letter_moment1,
      tsum_two_inv_pow_pnat]
    push_cast
    ring

theorem lenExp_valSum_sq (n : ℕ) :
    lenExp n (fun w => (Word.valSum w : ℝ≥0∞) ^ 2) = 4 * n ^ 2 + 2 * n := by
  induction n with
  | zero => simp [lenExp_zero]
  | succ n ih =>
    rw [lenExp_succ]
    have h : ∀ a : ℕ+, lenExp n (fun y => (Word.valSum (a :: y) : ℝ≥0∞) ^ 2) =
        ((a : ℕ) : ℝ≥0∞) ^ 2 + ((a : ℕ) : ℝ≥0∞) * (4 * n) + (4 * n ^ 2 + 2 * n) := by
      intro a
      have e : ∀ y : Word, (Word.valSum (a :: y) : ℝ≥0∞) ^ 2 =
          ((a : ℕ) : ℝ≥0∞) ^ 2 + (2 * (a : ℕ)) * (Word.valSum y : ℝ≥0∞) +
            (Word.valSum y : ℝ≥0∞) ^ 2 := by
        intro y; simp only [Word.valSum_cons, Nat.cast_add]; ring
      simp only [e]
      rw [lenExp_add n (fun y => ((a : ℕ) : ℝ≥0∞) ^ 2 + (2 * (a : ℕ)) * (Word.valSum y : ℝ≥0∞)),
        lenExp_add n (fun _ => ((a : ℕ) : ℝ≥0∞) ^ 2), lenExp_const, lenExp_const_mul,
        lenExp_valSum, ih]
      ring
    simp only [h, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_letter_moment1,
      tsum_letter_moment2, tsum_two_inv_pow_pnat, ← mul_assoc]
    push_cast
    ring

/-- The pointwise Chebyshev inequality, in `ℕ`. -/
theorem cheb_nat (x c D : ℕ) (h : ¬ (c - D ≤ x ∧ x ≤ c + D)) :
    (D + 1) ^ 2 + 2 * c * x ≤ x ^ 2 + c ^ 2 := by
  have h' : x + (D + 1) ≤ c ∨ c + (D + 1) ≤ x := by omega
  rcases h' with h' | h'
  · obtain ⟨e, he⟩ : ∃ e, c = x + (D + 1) + e := ⟨c - (x + (D + 1)), by omega⟩
    subst he; ring_nf; nlinarith
  · obtain ⟨e, he⟩ : ∃ e, x = c + (D + 1) + e := ⟨x - (c + (D + 1)), by omega⟩
    subst he; ring_nf; nlinarith

/-- The degree window `[c - D, c + D]` and its complement. -/
def degBad (c D : ℕ) : Set Word := {w | ¬ (c - D ≤ Word.valSum w ∧ Word.valSum w ≤ c + D)}

/-- **Chebyshev**: `(D + 1)^2 · P(|deg - 2n| > D) ≤ 2n`. -/
theorem sq_mul_lenProb_degBad_le (n D : ℕ) :
    ((D + 1 : ℕ) : ℝ≥0∞) ^ 2 * lenProb n (degBad (2 * n) D) ≤ 2 * n := by
  have hpt : ∀ w : Word, ((D + 1 : ℕ) : ℝ≥0∞) ^ 2 * (degBad (2 * n) D).indicator 1 w +
      ((2 * (2 * n) : ℕ) : ℝ≥0∞) * (Word.valSum w : ℝ≥0∞) ≤
      (Word.valSum w : ℝ≥0∞) ^ 2 + ((2 * n : ℕ) : ℝ≥0∞) ^ 2 := by
    intro w
    by_cases hw : w ∈ degBad (2 * n) D
    · simp only [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      have := cheb_nat (Word.valSum w) (2 * n) D hw
      exact_mod_cast (by nlinarith [this] : (D + 1) ^ 2 + 2 * (2 * n) * Word.valSum w ≤
        Word.valSum w ^ 2 + (2 * n) ^ 2)
    · simp only [Set.indicator_of_notMem hw, mul_zero, zero_add]
      have : 2 * (2 * n) * Word.valSum w ≤ Word.valSum w ^ 2 + (2 * n) ^ 2 := by
        nlinarith [sq_nonneg ((Word.valSum w : ℤ) - 2 * n)]
      exact_mod_cast this
  have hE := lenExp_mono n (fun w _ => hpt w)
  rw [lenExp_add, lenExp_const_mul, lenExp_const_mul, lenExp_add, lenExp_const, lenExp_valSum,
    lenExp_valSum_sq] at hE
  change _ * lenProb n _ + _ ≤ _ at hE
  have e1 : ((2 * (2 * n) : ℕ) : ℝ≥0∞) * (2 * n) = 8 * (n : ℝ≥0∞) ^ 2 := by push_cast; ring
  have e2 : 4 * (n : ℝ≥0∞) ^ 2 + 2 * n + ((2 * n : ℕ) : ℝ≥0∞) ^ 2 =
      2 * n + 8 * (n : ℝ≥0∞) ^ 2 := by push_cast; ring
  rw [e1, e2] at hE
  exact ENNReal.le_of_add_le_add_right (by finiteness) hE

/-- With `2^13 n ≤ (D + 1)^2`, the degree tail has probability at most `2^-12`. -/
theorem mul_lenProb_degBad_le_one {n D : ℕ} (h : 2 ^ 13 * n ≤ (D + 1) ^ 2) :
    4096 * lenProb n (degBad (2 * n) D) ≤ 1 := by
  have hc := sq_mul_lenProb_degBad_le n D
  have hB0 : ((D + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ 0 := by positivity
  have hBt : ((D + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ ⊤ := by finiteness
  rw [← ENNReal.mul_le_mul_iff_right hB0 hBt, mul_one, mul_left_comm]
  calc 4096 * (((D + 1 : ℕ) : ℝ≥0∞) ^ 2 * lenProb n (degBad (2 * n) D))
      ≤ 4096 * (2 * n) := by gcongr
    _ ≤ ((D + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
      have : 4096 * (2 * n) ≤ (D + 1) ^ 2 := by omega
      exact_mod_cast this

/-! ## The offset: `E[√off] ≤ 11` and `P(off ≤ 1) ≥ 5/4096` -/

/-- `√off(w)`, in `ℝ≥0∞`. -/
noncomputable def sqrtOff (w : Word) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (off w : ℝ))

/-- `√off(a y) ≤ u^a (1 + s √off(y))` with `u = 0.7072 ≥ √(1/2)` and `s = 1.7321 ≥ √3`. -/
theorem sqrtOff_cons_le (a : ℕ+) (y : Word) :
    sqrtOff (a :: y) ≤ ENNReal.ofReal ((7072 / 10000 : ℝ) ^ (a : ℕ)) *
      (1 + ENNReal.ofReal (17321 / 10000) * sqrtOff y) := by
  unfold sqrtOff
  have hx0 : 0 ≤ (off y : ℝ) := by exact_mod_cast off_nonneg y
  have ht0 : 0 ≤ Real.sqrt (off y : ℝ) := Real.sqrt_nonneg _
  have htx : Real.sqrt (off y : ℝ) ^ 2 = (off y : ℝ) := Real.sq_sqrt hx0
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hoff : ((off (a :: y) : ℚ) : ℝ) = ((2 : ℝ) ^ (a : ℕ))⁻¹ * (1 + 3 * (off y : ℝ)) := by
    rw [off_cons]; push_cast; rfl
  rw [hoff, Real.sqrt_le_left (by positivity)]
  have hu : ((2 : ℝ) ^ (a : ℕ))⁻¹ ≤ ((7072 / 10000 : ℝ) ^ 2) ^ (a : ℕ) := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : 1 + 3 * (off y : ℝ) ≤ (1 + 17321 / 10000 * Real.sqrt (off y : ℝ)) ^ 2 := by
    nlinarith [htx, ht0]
  calc ((2 : ℝ) ^ (a : ℕ))⁻¹ * (1 + 3 * (off y : ℝ))
      ≤ ((7072 / 10000 : ℝ) ^ 2) ^ (a : ℕ) *
          (1 + 17321 / 10000 * Real.sqrt (off y : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by rw [← pow_mul, mul_comm 2, pow_mul, mul_pow]

/-- `∑_{a ≥ 1} 2^-a u^a = u / (2 - u)`. -/
theorem tsum_two_inv_pow_mul_ofReal_pow {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 2) :
    ∑' a : ℕ+, (2⁻¹ : ℝ≥0∞) ^ (a : ℕ) * ENNReal.ofReal (u ^ (a : ℕ)) =
      ENNReal.ofReal (u / (2 - u)) := by
  have hr0 : 0 ≤ u / 2 := by positivity
  have hr1 : u / 2 < 1 := by linarith
  have hs : Summable (fun n : ℕ => (u / 2) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr0 hr1)
  have hval : ∑' n : ℕ, (u / 2) ^ (n + 1) = u / (2 - u) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
    have : (2 : ℝ) - u ≠ 0 := by linarith
    field_simp
  rw [← hval, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs,
    tsum_pnat_eq_tsum_succ (f := fun n => (2⁻¹ : ℝ≥0∞) ^ n * ENNReal.ofReal (u ^ n))]
  refine tsum_congr fun n => ?_
  rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hu0 _), ← inv_pow,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, mul_comm]

/-- **`E[√off] ≤ 11`** for words of every length. -/
theorem lenExp_sqrtOff_le (n : ℕ) : lenExp n sqrtOff ≤ ENNReal.ofReal 11 := by
  induction n with
  | zero => rw [lenExp_zero]; simp [sqrtOff]
  | succ n ih =>
    rw [lenExp_succ]
    have h : ∀ a : ℕ+, lenExp n (fun y => sqrtOff (a :: y)) ≤
        ENNReal.ofReal ((7072 / 10000 : ℝ) ^ (a : ℕ)) *
          (1 + ENNReal.ofReal (17321 / 10000) * ENNReal.ofReal 11) := by
      intro a
      calc lenExp n (fun y => sqrtOff (a :: y))
          ≤ lenExp n (fun y => ENNReal.ofReal ((7072 / 10000 : ℝ) ^ (a : ℕ)) *
              (1 + ENNReal.ofReal (17321 / 10000) * sqrtOff y)) :=
            lenExp_mono n fun y _ => sqrtOff_cons_le a y
        _ = ENNReal.ofReal ((7072 / 10000 : ℝ) ^ (a : ℕ)) *
              (1 + ENNReal.ofReal (17321 / 10000) * lenExp n sqrtOff) := by
            rw [lenExp_const_mul, lenExp_add n (fun _ => 1), lenExp_const, lenExp_const_mul]
        _ ≤ _ := by gcongr
    calc ∑' a : ℕ+, 2⁻¹ ^ (a : ℕ) * lenExp n (fun y => sqrtOff (a :: y))
        ≤ ∑' a : ℕ+, 2⁻¹ ^ (a : ℕ) * (ENNReal.ofReal ((7072 / 10000 : ℝ) ^ (a : ℕ)) *
            (1 + ENNReal.ofReal (17321 / 10000) * ENNReal.ofReal 11)) :=
          ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
      _ = ENNReal.ofReal (7072 / 10000 / (2 - 7072 / 10000)) *
            (1 + ENNReal.ofReal (17321 / 10000) * ENNReal.ofReal 11) := by
          simp only [← mul_assoc]
          rw [ENNReal.tsum_mul_right, tsum_two_inv_pow_mul_ofReal_pow (by norm_num) (by norm_num)]
      _ ≤ ENNReal.ofReal 11 := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Markov**: `P(off ≤ c) ≥ 1 - 11/q` whenever `0 < q` and `q^2 ≤ c`. -/
theorem one_sub_le_lenProb_off_le (n : ℕ) {c q : ℝ} (hq : 0 < q) (hqc : q ^ 2 ≤ c) :
    1 - 11 / q ≤ (lenProb n {w | (off w : ℝ) ≤ c}).toReal := by
  set S : Set Word := {w | (off w : ℝ) ≤ c} with hS
  have hpt : ∀ w : Word, ENNReal.ofReal q * Sᶜ.indicator 1 w ≤ sqrtOff w := by
    intro w
    by_cases hw : w ∈ Sᶜ
    · simp only [Set.indicator_of_mem hw, Pi.one_apply, mul_one, sqrtOff]
      apply ENNReal.ofReal_le_ofReal
      have : c < (off w : ℝ) := lt_of_not_ge hw
      rw [Real.le_sqrt' hq]
      linarith
    · simp [Set.indicator_of_notMem hw]
  have hM : ENNReal.ofReal q * lenProb n Sᶜ ≤ ENNReal.ofReal 11 := by
    unfold lenProb
    rw [← lenExp_const_mul]
    exact (lenExp_mono n fun w _ => hpt w).trans (lenExp_sqrtOff_le n)
  have hR : q * (lenProb n Sᶜ).toReal ≤ 11 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal (by norm_num)] at this
  have hsumR : (lenProb n S).toReal + (lenProb n Sᶜ).toReal = 1 := by
    have := congrArg ENNReal.toReal (lenProb_add_compl n S)
    rwa [ENNReal.toReal_add (lenProb_ne_top _ _) (lenProb_ne_top _ _),
      ENNReal.toReal_one] at this
  have : (lenProb n Sᶜ).toReal ≤ 11 / q := by rw [le_div_iff₀ hq]; linarith
  linarith

/-- First-letter decomposition of `off ≤ 1`: `off(a y) ≤ 1 ↔ off(y) ≤ (2^a - 1)/3`. -/
theorem setOf_cons_off_le_one (a : ℕ+) :
    {y : Word | a :: y ∈ {w : Word | (off w : ℝ) ≤ 1}} =
      {y : Word | (off y : ℝ) ≤ ((2 : ℝ) ^ (a : ℕ) - 1) / 3} := by
  ext y
  simp only [Set.mem_ofPred_eq, off_cons]
  push_cast
  rw [inv_mul_le_iff₀ (by positivity), mul_one, le_div_iff₀ (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Integer lower bounds for `√((2^a - 1)/3)`, `9 ≤ a ≤ 16`. -/
def sqrtLow : ℕ → ℝ
  | 9 => 13
  | 10 => 18
  | 11 => 26
  | 12 => 36
  | 13 => 52
  | 14 => 73
  | 15 => 104
  | 16 => 147
  | _ => 1

/-- **`P(off ≤ 1) ≥ 5/4096`** for words of every length. -/
theorem lenProb_off_le_one (d : ℕ) : 5 / 4096 ≤ (lenProb d {w | (off w : ℝ) ≤ 1}).toReal := by
  cases d with
  | zero =>
    unfold lenProb
    rw [lenExp_zero]
    norm_num
  | succ n =>
    set g : ℕ → ℝ≥0∞ := fun k =>
      (2⁻¹ : ℝ≥0∞) ^ k * lenProb n {y : Word | (off y : ℝ) ≤ ((2 : ℝ) ^ k - 1) / 3} with hg
    have hT : lenProb (n + 1) {w | (off w : ℝ) ≤ 1} = ∑' k : ℕ, g (k + 1) := by
      rw [lenProb_succ]
      simp only [setOf_cons_off_le_one]
      exact tsum_pnat_eq_tsum_succ (f := g)
    have hle : ∑ k ∈ Finset.Ico 8 16, g (k + 1) ≤ lenProb (n + 1) {w | (off w : ℝ) ≤ 1} := by
      rw [hT]; exact ENNReal.sum_le_tsum _
    have hgt : ∀ k, g k ≠ ⊤ := fun k =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (lenProb_ne_top _ _)
    have hR := ENNReal.toReal_mono (lenProb_ne_top _ _) hle
    rw [ENNReal.toReal_sum fun k _ => hgt (k + 1)] at hR
    have hterm : ∀ k ∈ Finset.Ico 8 16,
        (2⁻¹ : ℝ) ^ (k + 1) * (1 - 11 / sqrtLow (k + 1)) ≤ (g (k + 1)).toReal := by
      intro k hk
      have hq : 0 < sqrtLow (k + 1) ∧ sqrtLow (k + 1) ^ 2 ≤ ((2 : ℝ) ^ (k + 1) - 1) / 3 := by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
        interval_cases k <;> norm_num [sqrtLow]
      rw [hg]
      simp only
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      exact mul_le_mul_of_nonneg_left (one_sub_le_lenProb_off_le n hq.1 hq.2) (by positivity)
    have hsum := Finset.sum_le_sum hterm
    have hval : (5 / 4096 : ℝ) ≤
        ∑ k ∈ Finset.Ico 8 16, (2⁻¹ : ℝ) ^ (k + 1) * (1 - 11 / sqrtLow (k + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [sqrtLow]
    linarith

/-! ## Main theorem -/

/-- The finite sum `wordMassOf` is the probability of the window event. -/
theorem wordMassOf_eq_toReal (d lo hi : ℕ) :
    wordMassOf d lo hi =
      (lenProb d {w | lo ≤ Word.valSum w ∧ Word.valSum w ≤ hi ∧ off w ≤ 1}).toReal := by
  have hfin : {w : Word | IsWindowWord d lo hi w}.Finite :=
    (Word.finite_setOf_valSum_le hi).subset fun w hw => hw.2.2.1
  rw [wordMassOf, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp_rw [← inv_pow]
  rw [← toReal_geomMass_coe_finset, Set.Finite.coe_toFinset]
  congr 1
  rw [show {w : Word | IsWindowWord d lo hi w} = {x : Word | x.length = d ∧
      (lo ≤ Word.valSum x ∧ Word.valSum x ≤ hi ∧ off x ≤ 1)} from rfl,
    geomMass_setOf_length_and]
  unfold lenProb lenExp
  refine tsum_congr fun w => ?_
  by_cases h : lo ≤ Word.valSum (w : Word) ∧ Word.valSum (w : Word) ≤ hi ∧ off (w : Word) ≤ 1
  · rw [Set.indicator_of_mem (s := {x : Word | lo ≤ Word.valSum x ∧ Word.valSum x ≤ hi ∧
      off x ≤ 1}) h, Set.indicator_of_mem (s := {x : Word | lo ≤ Word.valSum x ∧
      Word.valSum x ≤ hi ∧ off x ≤ 1}) h, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (s := {x : Word | lo ≤ Word.valSum x ∧ Word.valSum x ≤ hi ∧
      off x ≤ 1}) h, Set.indicator_of_notMem (s := {x : Word | lo ≤ Word.valSum x ∧
      Word.valSum x ≤ hi ∧ off x ≤ 1}) h, mul_zero]

/-- **Lemma 3, numeric part.** If `2^13 d ≤ (D+1)^2`, then `m_F ≥ 1/1024` for the window
`[2d - D, 2d + D]`. -/
theorem inv_1024_le_wordMassOf {d D : ℕ} (h : 2 ^ 13 * d ≤ (D + 1) ^ 2) :
    (1 : ℝ) / 1024 ≤ wordMassOf d (2 * d - D) (2 * d + D) := by
  rw [wordMassOf_eq_toReal]
  have hsub := lenProb_le_add d {w : Word | (off w : ℝ) ≤ 1}
    {w | 2 * d - D ≤ Word.valSum w ∧ Word.valSum w ≤ 2 * d + D ∧ off w ≤ 1}
    (degBad (2 * d) D) (by
      intro w _ hw
      by_cases hb : w ∈ degBad (2 * d) D
      · exact Or.inr hb
      · left
        simp only [degBad, Set.mem_ofPred_eq, not_not] at hb
        have hw' : (off w : ℝ) ≤ 1 := hw
        exact ⟨hb.1, hb.2, by exact_mod_cast hw'⟩)
  have hR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨lenProb_ne_top _ _, lenProb_ne_top _ _⟩) hsub
  rw [ENNReal.toReal_add (lenProb_ne_top _ _) (lenProb_ne_top _ _)] at hR
  have hbadR : 4096 * (lenProb d (degBad (2 * d) D)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (mul_lenProb_degBad_le_one h)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofNat] at this
  have hoff := lenProb_off_le_one d
  linarith

/-! ## Parameter facts for `d = 5 q*`, `D = 2^89` -/

theorem two_pow_162_le_conductor : 2 ^ 162 ≤ conductor := by
  rw [conductor_value]; norm_num

/-- The window is wide enough for Chebyshev at `d = 5q*`. -/
theorem chebyshev_tsHalfWidth : 2 ^ 13 * tsLen ≤ (tsHalfWidth + 1) ^ 2 := by
  rw [tsLen.eq_1, tsHalfWidth.eq_1, conductor_value]
  norm_num

/-- `4 · 3^(6q) ≤ 2^(10q - 2^89)` for `q ≥ 2^100`, without evaluating `3^(6q)`. -/
theorem four_mul_three_pow_le_two_pow_aux (q : ℕ) (hq : 2 ^ 100 ≤ q) :
    4 * 3 ^ (q + 5 * q) ≤ 2 ^ (2 * (5 * q) - 2 ^ 89) := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 25 ∧ q = 25 * k + j :=
    ⟨q / 25, q % 25, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 25).symm⟩
  have h1 : 3 ^ (25 * k + j + 5 * (25 * k + j)) = (3 ^ 150) ^ k * 3 ^ (6 * j) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2 : 3 ^ (6 * j) ≤ 2 ^ 229 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 6 * j ≤ 144)).trans (by norm_num)
  have h3 : (3 : ℕ) ^ 150 ≤ 2 ^ 238 := by norm_num
  have h4 : 238 * k + 231 ≤ 2 * (5 * (25 * k + j)) - 2 ^ 89 := by
    norm_num at hq ⊢; omega
  calc 4 * 3 ^ (25 * k + j + 5 * (25 * k + j)) = 4 * ((3 ^ 150) ^ k * 3 ^ (6 * j)) := by rw [h1]
    _ ≤ 4 * ((2 ^ 238) ^ k * 2 ^ 229) := by gcongr
    _ = 2 ^ (238 * k + 231) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (2 * (5 * (25 * k + j)) - 2 ^ 89) := Nat.pow_le_pow_right (by norm_num) h4

/-- Every degree in the window is large: `4 · 3^(6q*) ≤ 2^(10q* - 2^89)`. -/
theorem four_mul_three_pow_le_two_pow_tsDegLo :
    4 * 3 ^ (conductor + tsLen) ≤ 2 ^ tsDegLo := by
  have hq : 2 ^ 100 ≤ conductor :=
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans two_pow_162_le_conductor
  have h := four_mul_three_pow_le_two_pow_aux conductor hq
  rw [tsDegLo.eq_1, tsLen.eq_1, tsHalfWidth.eq_1]
  exact h

/-- The window length is small: `(5/4) · (2^90 + 1) · 1024 ≤ 2^101`. -/
theorem window_mul_le : (5 / 4 : ℝ) * ((tsDegHi + 1 - tsDegLo : ℕ) : ℝ) * 1024 ≤ 2 ^ 101 := by
  have hc := two_pow_162_le_conductor
  have e : tsDegHi + 1 - tsDegLo = 2 ^ 90 + 1 := by
    rw [tsDegHi.eq_1, tsDegLo.eq_1, tsLen.eq_1, tsHalfWidth.eq_1]
    generalize conductor = q at hc ⊢
    norm_num at hc ⊢
    omega
  rw [e]
  norm_num

end CollatzPosDens.Level
