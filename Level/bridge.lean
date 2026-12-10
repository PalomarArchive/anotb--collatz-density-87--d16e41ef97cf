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
public import CollatzPosDens.Maps.AffineIdentity
public import CollatzPosDens.Maps.Collatz
public import CollatzPosDens.Maps.CollatzOfInverse
public import CollatzPosDens.Maps.ConcatAdmissible
public import CollatzPosDens.Maps.OrbitHitsSeedOnce
public import CollatzPosDens.Maps.Syracuse
public import CollatzPosDens.Recipe.PhQstarValue
public import CollatzPosDens.Recipe.SeedShift
public import CollatzPosDens.Seed.PullbackEval
public import Level.Defs

/-!
# (T2) Bridge: a target in `T*` gives an `r`-step `1`-good seed

* `collatz_iterate_of_collatzAccel_iterate`: a Syracuse path of `r` steps lifts to a Collatz
  path of `k` steps with `2^k u ≤ 8^r M`.
* `not_syrPeriodic_of_collatzAccel_iterate_eq_one`: `M > 1` reaching `1` is not periodic.
* `exists_goodSeedR_one_of_mem_tStar`: the bridge (T2).

Proof of the bridge: the word `w` witnessing `t' mod 3^(6q*) ∈ T*` is admissible from the
canonical representative `v`; since `|w| = d ≤ q + d` and `t' ≡ v mod 3^(q+d)`, it is admissible
from `t'` with `src w t' = src w v + 3^q (t' / 3^(q+d)) 2^deg` (precision transport, from the
affine identity). `M = src w t'` is then a positive odd natural with `S^d M = t'`, its class
mod `3^q*` is the class of `src w v` (so in `G`), and `M 3^d = (t' - off w) 2^deg` gives the
height bounds.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level


/-! ## Syracuse paths lift to Collatz paths -/

/-- Along a Syracuse path of `r` steps from an odd `M` to `u`, the Collatz map reaches `u` in
some `k` steps with `2^k u ≤ 8^r M` (each odd step `x ↦ (3x+1)/2^v` costs `1 + v` Collatz steps
and `2^(1+v) S(x) = 2(3x+1) ≤ 8x`). -/
theorem collatz_iterate_of_collatzAccel_iterate {M u r : ℕ} (hM : Odd M)
    (h : collatzAccel^[r] M = u) : ∃ k : ℕ, collatz^[k] M = u ∧ 2 ^ k * u ≤ 8 ^ r * M := by
  induction r generalizing M with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    exact ⟨0, by simpa using h, by simp [h]⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨k, hk, hku⟩ := ih (odd_collatzAccel M) h
    have hv : 2 ^ padicValNat 2 (3 * M + 1) * collatzAccel M = 3 * M + 1 :=
      two_pow_mul_collatzAccel M
    generalize padicValNat 2 (3 * M + 1) = v at hv
    have hstep : collatz^[v + 1] M = collatzAccel M := by
      rw [Function.iterate_succ_apply, collatz_of_odd hM, ← hv, collatz_iterate_two_pow_mul]
    refine ⟨k + (v + 1), by rw [Function.iterate_add_apply, hstep, hk], ?_⟩
    have hM1 : 1 ≤ M := hM.pos
    calc 2 ^ (k + (v + 1)) * u = 2 * 2 ^ v * (2 ^ k * u) := by ring
      _ ≤ 2 * 2 ^ v * (8 ^ r * collatzAccel M) := Nat.mul_le_mul_left _ hku
      _ = 8 ^ r * (2 * (2 ^ v * collatzAccel M)) := by ring
      _ = 8 ^ r * (2 * (3 * M + 1)) := by rw [hv]
      _ ≤ 8 ^ r * (8 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 ^ (r + 1) * M := by ring

/-- A number `M > 1` whose Syracuse orbit reaches `1` is not Syracuse-periodic. -/
theorem not_syrPeriodic_of_collatzAccel_iterate_eq_one {M r : ℕ} (hM : 1 < M)
    (h : collatzAccel^[r] M = 1) : ¬ SyrPeriodic M := by
  rintro ⟨j, hj, hjM⟩
  have hper : collatzAccel^[j * r] M = M := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hjM r
  have hle : r ≤ j * r := Nat.le_mul_of_pos_left r hj
  have h1 : collatzAccel^[j * r] M = 1 := by
    rw [show j * r = (j * r - r) + r by omega, Function.iterate_add_apply, h]
    exact Function.iterate_fixed collatzAccel_one _
  omega

/-! ## Precision transport -/

/-- Difference of two sources along the same word: `src u R - src u R' = (R - R') 2^A / 3^|u|`
(from the affine identity `R = ω(u) src(u, R) + off(u)`). -/
theorem src_sub_src (u : Word) (R R' : ℚ) :
    src u R - src u R' = (R - R') * 2 ^ Word.valSum u / 3 ^ u.length := by
  have h1 := eq_weight_mul_src_add_off u R
  have h2 := eq_weight_mul_src_add_off u R'
  have hw : Word.weight u = 3 ^ u.length / 2 ^ Word.valSum u := rfl
  have key : R - R' = 3 ^ u.length / 2 ^ Word.valSum u * (src u R - src u R') := by
    rw [← hw]
    linear_combination h1 - h2
  rw [key]
  field_simp

/-- Shifting the starting point by `3^e c`, `|u| ≤ e`, shifts the source by `3^(e-|u|) c 2^A`. -/
theorem src_add_three_pow_mul (u : Word) (R : ℚ) {e : ℕ} (c : ℚ) (hle : u.length ≤ e) :
    src u (R + 3 ^ e * c) = src u R + 3 ^ (e - u.length) * c * 2 ^ Word.valSum u := by
  have hs := src_sub_src u (R + 3 ^ e * c) R
  have h3 : (3 : ℚ) ^ e = 3 ^ (e - u.length) * 3 ^ u.length := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have : src u (R + 3 ^ e * c) = src u R + (R + 3 ^ e * c - R) * 2 ^ Word.valSum u /
      3 ^ u.length := by linarith
  rw [this, h3]
  field_simp
  ring

/-- **Precision transport.** A word of length `≤ e` admissible from `v` stays admissible from
`v + 3^e c`. -/
theorem admissible_add_three_pow_mul {w : Word} {v c e : ℕ} (hle : w.length ≤ e)
    (h : Admissible (v : ℚ) w) : Admissible ((v + 3 ^ e * c : ℕ) : ℚ) w := by
  rw [admissible_iff_exists_int] at h ⊢
  intro i hi
  obtain ⟨n, hn⟩ := h i hi
  have hlen : (w.take i).length = i := by simp; omega
  refine ⟨n + 3 ^ (e - i) * c * 2 ^ Word.valSum (w.take i), ?_⟩
  rw [inverseOrbit] at hn ⊢
  have hs := src_add_three_pow_mul (w.take i) (v : ℚ) (c : ℚ) (e := e) (by omega)
  rw [hlen] at hs
  push_cast
  rw [hs, hn]

/-! ## The seed attached to a target in `tStarOf` -/

/-- A target `t'` (odd, positive) whose class lies in `tStarOf q d lo hi G` has a source
`M = src w t'` along a window word `w`: `M` is odd, `S^d M = t'`, `M 3^d = (t' - off w) 2^deg`,
and `M mod 3^q ∈ G`. -/
theorem exists_seed_of_mem_tStarOf {q d lo hi : ℕ} {G : Set (ResidueGroup q)} {t' : ℕ}
    (hodd : Odd t') (hT : (t' : ResidueGroup (q + d)) ∈ tStarOf q d lo hi G) :
    ∃ (M : ℕ) (w : Word), IsWindowWord d lo hi w ∧
      (M : ℚ) * 3 ^ d = ((t' : ℚ) - off w) * 2 ^ Word.valSum w ∧ Odd M ∧
      collatzAccel^[d] M = t' ∧ (M : ResidueGroup q) ∈ G := by
  obtain ⟨w, hw, hadm, hG⟩ := hT
  have hlen : w.length = d := hw.1
  rw [ZMod.val_natCast] at hadm hG
  have ht' : t' % 3 ^ (q + d) + 3 ^ (q + d) * (t' / 3 ^ (q + d)) = t' := Nat.mod_add_div _ _
  generalize t' % 3 ^ (q + d) = v at hadm hG ht'
  generalize t' / 3 ^ (q + d) = c at ht'
  have hadm' : Admissible ((t' : ℤ) : ℚ) w := by
    have := admissible_add_three_pow_mul (c := c) (e := q + d) (by omega) hadm
    rw [ht'] at this
    exact_mod_cast this
  have hpos : (0 : ℤ) < t' := by exact_mod_cast hodd.pos
  have hoddZ : Odd (t' : ℤ) := by exact_mod_cast hodd
  obtain ⟨M, hM, hiter⟩ := hadm'.exists_collatzAccel_iterate_src hpos hoddZ
  obtain ⟨m, hm, -, hmodd⟩ := hadm'.exists_src_eq_pos_odd hpos hoddZ
  have hMm : (M : ℤ) = m := by exact_mod_cast hM.symm.trans hm
  have hMQ : src w (t' : ℚ) = M := by exact_mod_cast hM
  refine ⟨M, w, hw, ?_, ?_, ?_, ?_⟩
  · have h := eq_weight_mul_src_add_off w (t' : ℚ)
    rw [hMQ, show Word.weight w = 3 ^ w.length / 2 ^ Word.valSum w from rfl, hlen] at h
    have h2 : (0 : ℚ) < 2 ^ Word.valSum w := by positivity
    field_simp at h
    linear_combination -h
  · rw [← Int.odd_coe_nat, hMm]
    exact hmodd
  · rw [hlen] at hiter
    exact_mod_cast hiter
  · -- the source from the representative differs from `M` by a multiple of `3^q`
    have hs := src_add_three_pow_mul w (v : ℚ) (c : ℚ) (e := q + d) (by omega)
    have hcast : ((v : ℚ) + 3 ^ (q + d) * (c : ℚ)) = (t' : ℚ) := by exact_mod_cast ht'
    rw [hcast, hMQ, hlen, show q + d - d = q by omega] at hs
    have hsrc : src w (v : ℚ) =
        (((M : ℤ) - 3 ^ q * (c : ℤ) * 2 ^ Word.valSum w : ℤ) : ℚ) := by
      push_cast
      linarith
    rw [hsrc, Rat.num_intCast] at hG
    push_cast at hG
    rw [three_pow_self_residueGroup, zero_mul, zero_mul, sub_zero] at hG
    exact hG

/-! ## Numeric facts about the parameters

All large quantities (`conductor`, `tsLen`, `2^350`, `seedHeight`) enter the inequalities below
as variables, so that the kernel never tries to evaluate a power with a huge exponent. -/

theorem tsLen_eq : tsLen = 5 * conductor := by rw [tsLen]

set_option exponentiation.threshold 512 in
theorem tsLen_le : tsLen ≤ 2 ^ 319 := by
  rw [tsLen, conductor_value]
  norm_num

set_option exponentiation.threshold 512 in
theorem tsLen_add_le_seedStepBound {r' : ℕ} (hr' : r' ≤ 2 ^ 319) :
    r' + tsLen ≤ seedStepBound := by
  rw [seedStepBound_def]
  calc r' + tsLen ≤ 2 ^ 319 + 2 ^ 319 := Nat.add_le_add hr' tsLen_le
    _ = 2 ^ 320 := by norm_num

theorem lower_exp_le : 66176 + 8 * conductor ≤ tsDegLo := by
  rw [tsDegLo, tsLen, tsHalfWidth, conductor_value]
  norm_num

set_option exponentiation.threshold 512 in
theorem upper_exp_le : 2 ^ 350 + tsDegHi ≤ seedHeight := by
  rw [tsDegHi, tsLen, tsHalfWidth, seedHeight_def, conductor_value]
  norm_num

/-- `2^K · 3^d < 2 · 2^lo` when `d = 5q` and `K + 8q ≤ lo` (using `3^5 ≤ 2^8`). -/
theorem two_pow_mul_three_pow_lt_of {K q d lo : ℕ} (hd : d = 5 * q) (hlo : K + 8 * q ≤ lo) :
    2 ^ K * 3 ^ d < 2 * 2 ^ lo := by
  have h3 : 3 ^ d ≤ 2 ^ (8 * q) := by
    rw [hd, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h4 : 2 ^ K * 2 ^ (8 * q) ≤ 2 ^ lo := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hlo
  have h5 : 0 < 2 ^ lo := by positivity
  calc 2 ^ K * 3 ^ d ≤ 2 ^ K * 2 ^ (8 * q) := Nat.mul_le_mul_left _ h3
    _ ≤ 2 ^ lo := h4
    _ < 2 * 2 ^ lo := by omega

/-- `2^66176 · 3^tsLen < 2 · 2^tsDegLo`. -/
theorem two_pow_mul_three_pow_tsLen_lt : 2 ^ 66176 * 3 ^ tsLen < 2 * 2 ^ tsDegLo :=
  two_pow_mul_three_pow_lt_of tsLen_eq lower_exp_le

/-! ## From the seed data to `GoodSeedR 1 M` -/

/-- Lower bound: `M 3^d = (t' - off w) 2^deg`, `t' ≥ 3`, `off w ≤ 1`, `lo ≤ deg` and
`2^K 3^d < 2 · 2^lo` give `2^K < M`. -/
theorem two_pow_lt_of_eq {M t' d lo K : ℕ} {w : Word} (ht3 : 3 ≤ t') (hoff : off w ≤ 1)
    (hlo : lo ≤ Word.valSum w) (heq : (M : ℚ) * 3 ^ d = ((t' : ℚ) - off w) * 2 ^ Word.valSum w)
    (hK : 2 ^ K * 3 ^ d < 2 * 2 ^ lo) : 2 ^ K < M := by
  have ht3' : (3 : ℚ) ≤ t' := by exact_mod_cast ht3
  have hA : ((2 ^ K * 3 ^ d : ℕ) : ℚ) < ((2 * 2 ^ lo : ℕ) : ℚ) := by exact_mod_cast hK
  have hB : (2 : ℚ) ^ lo ≤ 2 ^ Word.valSum w := pow_le_pow_right₀ (by norm_num) hlo
  have hC : (2 : ℚ) * 2 ^ lo ≤ ((t' : ℚ) - off w) * 2 ^ Word.valSum w :=
    mul_le_mul (by linarith) hB (by positivity) (by linarith)
  push_cast at hA
  have h3pos : (0 : ℚ) < 3 ^ d := by positivity
  have : (2 : ℚ) ^ K * 3 ^ d < (M : ℚ) * 3 ^ d := by linarith
  have := lt_of_mul_lt_mul_right this h3pos.le
  exact_mod_cast this

/-- Upper bound: `M 3^d ≤ t' 2^hi`, `t' < 2^E` and `E + hi ≤ H` give `M < 2^H · 1` (stated
with the factor `1` so that it matches the `upper` field at `t = 1` syntactically). -/
theorem lt_two_pow_of_le {M t' d hi E H : ℕ} (hA : M * 3 ^ d ≤ t' * 2 ^ hi) (hlt : t' < 2 ^ E)
    (hE : E + hi ≤ H) : M < 2 ^ H * 1 := by
  rw [Nat.mul_one]
  have hM3 : M ≤ M * 3 ^ d := Nat.le_mul_of_pos_right M (by positivity)
  have hlt' : t' * 2 ^ hi < 2 ^ E * 2 ^ hi := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  have hpow : 2 ^ E * 2 ^ hi ≤ 2 ^ H := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hE
  exact lt_of_le_of_lt (hM3.trans hA) (lt_of_lt_of_le hlt' hpow)

/-- `M 3^d ≤ t' 2^hi` from `M 3^d = (t' - off w) 2^deg`, `0 ≤ off w`, `deg ≤ hi`. -/
theorem mul_three_pow_le_of_eq {M t' d hi : ℕ} {w : Word} (hhi : Word.valSum w ≤ hi)
    (heq : (M : ℚ) * 3 ^ d = ((t' : ℚ) - off w) * 2 ^ Word.valSum w) :
    M * 3 ^ d ≤ t' * 2 ^ hi := by
  have hoff0 : 0 ≤ off w := off_nonneg w
  have hA : (M : ℚ) * 3 ^ d ≤ (t' : ℚ) * 2 ^ hi := by
    rw [heq]
    have hB : (2 : ℚ) ^ Word.valSum w ≤ 2 ^ hi := pow_le_pow_right₀ (by norm_num) hhi
    exact mul_le_mul (by linarith) hB (by positivity) (by positivity)
  exact_mod_cast hA

/-- Assembly of `GoodSeedR 1 M` from the seed data (all large parameters as variables). -/
theorem goodSeedR_one_of_seed {M t' r' d lo hi E : ℕ} {w : Word} (hodd : Odd t') (h1 : 1 < t')
    (hlt : t' < 2 ^ E) (hreach : collatzAccel^[r'] t' = 1) (hstep : r' + d ≤ seedStepBound)
    (hlo : lo ≤ Word.valSum w) (hhi : Word.valSum w ≤ hi) (hoff : off w ≤ 1)
    (heq : (M : ℚ) * 3 ^ d = ((t' : ℚ) - off w) * 2 ^ Word.valSum w) (hModd : Odd M)
    (hiter : collatzAccel^[d] M = t') (hG : (M : ResidueGroup conductor) ∈ GoodSet)
    (hK : 2 ^ 66176 * 3 ^ d < 2 * 2 ^ lo) (hE : E + hi ≤ seedHeight) : GoodSeedR 1 M := by
  have ht3 : 3 ≤ t' := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hlower : 2 ^ 66176 < M := two_pow_lt_of_eq ht3 hoff hlo heq hK
  have hM1 : 1 < M := lt_of_le_of_lt Nat.one_le_two_pow hlower
  have hreachM : collatzAccel^[r' + d] M = 1 := by
    rw [Function.iterate_add_apply, hiter, hreach]
  obtain ⟨k, hk, hk8⟩ := collatz_iterate_of_collatzAccel_iterate hModd hreachM
  refine ⟨⟨r' + d, hstep, k, ?_, hk, ?_⟩, hModd,
    not_syrPeriodic_of_collatzAccel_iterate_eq_one hM1 hreachM, ?_, ?_, ?_⟩
  · simpa using hreachM
  · simpa using hk8
  · rw [seedShift_eq, Nat.mul_one]
    exact hlower
  · exact lt_two_pow_of_le (mul_three_pow_le_of_eq hhi heq) hlt hE
  · have h := weightedCentralSum_eq_pullbackDensity (M : ℤ)
    push_cast at h
    rw [h]
    exact hG

/-! ## The bridge -/

/-- **(T2) Bridge.** An odd `t' > 1`, `t' < 2^2^350`, reaching `1` in `r' ≤ 2^319` Syracuse
steps, with class mod `3^(6q*)` in `T*`, yields an `r`-step `1`-good seed (namely
`M = src w t'` for the word `w` witnessing membership, with `r = 5q* + r'`). -/
theorem exists_goodSeedR_one_of_mem_tStar {t' r' : ℕ} (hodd : Odd t') (h1 : 1 < t')
    (hlt : t' < 2 ^ 2 ^ 350) (hr' : r' ≤ 2 ^ 319) (hreach : collatzAccel^[r'] t' = 1)
    (hT : (t' : ResidueGroup (conductor + tsLen)) ∈ TStar) : ∃ M : ℕ, GoodSeedR 1 M := by
  obtain ⟨M, w, ⟨-, hlo, hhi, hoff⟩, heq, hModd, hiter, hG⟩ :=
    exists_seed_of_mem_tStarOf (lo := tsDegLo) (hi := tsDegHi) hodd hT
  exact ⟨M, goodSeedR_one_of_seed hodd h1 hlt hreach (tsLen_add_le_seedStepBound hr') hlo hhi
    hoff heq hModd hiter hG two_pow_mul_three_pow_tsLen_lt upper_exp_le⟩

end CollatzPosDens.Level
