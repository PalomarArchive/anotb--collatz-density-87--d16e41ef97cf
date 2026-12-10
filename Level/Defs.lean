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

/-!
# Removing one exponential level for `t = 1`: shared definitions

The definitions used by every file of the `Level` library (`GoodSeedR`, `levelConstant`,
`levelDensity`, `GoodSet`, `IsWindowWord`, `wordMassOf`, `tStarOf`, `TStar`,
`SingleTargetSeedHyp`).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level

/- ============================ BEGIN SHARED DEFINITIONS ============================ -/

/-- The seed log-height `H = 2^351` (opaque: never evaluate `2 ^ seedHeight`). -/
@[irreducible] def seedHeight : ℕ := 2 ^ 351

theorem seedHeight_def : seedHeight = 2 ^ 351 := by unfold seedHeight; rfl

/-- The bound `R = 2^320` on the number of Syracuse steps from a seed to its target. -/
@[irreducible] def seedStepBound : ℕ := 2 ^ 320

theorem seedStepBound_def : seedStepBound = 2 ^ 320 := by unfold seedStepBound; rfl

/-- `2^2^e`, with the exponent a parameter so that the kernel never evaluates it. -/
def levelConstantOf (e : ℕ) : ℕ := 2 ^ 2 ^ e

theorem levelConstantOf_def (e : ℕ) : levelConstantOf e = 2 ^ 2 ^ e := rfl

/-- The new density denominator `D_A = 2^2^353` (opaque). -/
@[irreducible] def levelConstant : ℕ := levelConstantOf 353

theorem levelConstant_eq_levelConstantOf : levelConstant = levelConstantOf 353 := by
  unfold levelConstant; rfl

theorem levelConstant_def : levelConstant = 2 ^ 2 ^ 353 :=
  levelConstant_eq_levelConstantOf.trans (levelConstantOf_def 353)

/-- The new density constant `1 / 2^2^353`, written like the challenge's `collatzDensity`. -/
def levelDensity : ℚ := 1 / 2 ^ 2 ^ 353

/-- **`r`-step `t`-good seed.** Same fields as `CollatzPosDens.GoodSeed t M`, except:
* `reach` replaces `two_pow_mul`: `M` reaches the odd part of `t` in `r ≤ 2^320` Syracuse
  steps, and reaches `t` in `k` Collatz steps with `2^k t ≤ 8^r M` (for odd `M` and `t = 1`
  the second part follows from the first, see `collatz_iterate_of_collatzAccel_iterate`);
* `upper` is `M < 2^seedHeight * t` with `seedHeight = 2^351` instead of `M < 2^(5·3^q*) t`. -/
structure GoodSeedR (t M : ℕ) : Prop where
  /-- Multi-step relation to the target, with step and halving control. -/
  reach : ∃ r ≤ seedStepBound, ∃ k : ℕ, collatzAccel^[r] M = t / 2 ^ padicValNat 2 t ∧
    collatz^[k] M = t ∧ 2 ^ k * t ≤ 8 ^ r * M
  /-- The seed is odd. -/
  odd : Odd M
  /-- The seed is not Syracuse-periodic. -/
  not_syrPeriodic : ¬ SyrPeriodic M
  /-- `2^{σ_sd} t < M` (`σ_sd = 66176`). -/
  lower : 2 ^ seedShift * t < M
  /-- `M < 2^H t` with `H = seedHeight = 2^351`. -/
  upper : M < 2 ^ seedHeight * t
  /-- `Z_{N_*}(M) > 6/7 + 2^-28`. -/
  lt_weightedCentralSum :
    (tailMargin : ℝ) + (centralSumMargin : ℝ) < weightedCentralSum generationThreshold (M : ℚ)

/-- The good residue set `G = {y mod 3^q* : Ψ(y) > 6/7 + 2^-28}`. -/
def GoodSet : Set (ResidueGroup conductor) :=
  {y | (tailMargin : ℝ) + (centralSumMargin : ℝ) < pullbackDensity y}

/-- The word family `F(d, lo, hi)`: length `d`, degree in `[lo, hi]`, real offset `≤ 1`. -/
def IsWindowWord (d lo hi : ℕ) (w : Word) : Prop :=
  w.length = d ∧ lo ≤ Word.valSum w ∧ Word.valSum w ≤ hi ∧ off w ≤ 1

/-- `m_F = ∑_{w ∈ F} 2^-deg(w)`, the probability that `d` i.i.d. `Geom(1/2)` letters
(`P(a) = 2^-a`, `a ≥ 1`) form a word of `F(d, lo, hi)`. -/
noncomputable def wordMassOf (d lo hi : ℕ) : ℝ :=
  ∑ᶠ w ∈ {w : Word | IsWindowWord d lo hi w}, ((2 : ℝ) ^ Word.valSum w)⁻¹

/-- The generic target set of Lemma 3: classes `t mod 3^(q+d)` such that some `w ∈ F(d, lo, hi)`
is admissible from the canonical representative `t.val ∈ [0, 3^(q+d))` and has source in `G`
mod `3^q`. -/
def tStarOf (q d lo hi : ℕ) (G : Set (ResidueGroup q)) : Set (ResidueGroup (q + d)) :=
  {t | ∃ w : Word, IsWindowWord d lo hi w ∧ Admissible (t.val : ℚ) w ∧
    ((src w (t.val : ℚ)).num : ResidueGroup q) ∈ G}

/-- Backward length `d = 5 q*`. -/
def tsLen : ℕ := 5 * conductor

/-- Half-width of the degree window, `2^89` (about `√(2^13 · 2d)`, enough for Chebyshev). -/
def tsHalfWidth : ℕ := 2 ^ 89

/-- Lower end of the degree window, `2d - 2^89`. -/
def tsDegLo : ℕ := 2 * tsLen - tsHalfWidth

/-- Upper end of the degree window, `2d + 2^89`. -/
def tsDegHi : ℕ := 2 * tsLen + tsHalfWidth

/-- **The target set `T*`** of residues mod `3^(q* + 5q*) = 3^(6q*)`. -/
def TStar : Set (ResidueGroup (conductor + tsLen)) :=
  tStarOf conductor tsLen tsDegLo tsDegHi GoodSet

/-- **The single-target seed hypothesis.** Some odd `t' > 1` with `t' < 2^2^350` reaches `1` in
at most `2^319` Syracuse steps and has its class mod `3^(6q*)` in `T*`. -/
def SingleTargetSeedHyp : Prop :=
  ∃ t' r' : ℕ, Odd t' ∧ 1 < t' ∧ t' < 2 ^ 2 ^ 350 ∧ r' ≤ 2 ^ 319 ∧
    collatzAccel^[r'] t' = 1 ∧ ((t' : ResidueGroup (conductor + tsLen)) ∈ TStar)

/- ============================= END SHARED DEFINITIONS ============================= -/

/-! ## Parametric seed interface

The seed log-height `H` and the step bound `R` become parameters, so that seeds of any height
(e.g. from a Korobov-range construction) feed the same chain. -/

/-- `GoodSeedR` with the log-height `seedHeight` replaced by `H` and the step bound
`seedStepBound` replaced by `R`. -/
structure GoodSeedRP (H R t M : ℕ) : Prop where
  /-- Multi-step relation to the target, with step and halving control. -/
  reach : ∃ r ≤ R, ∃ k : ℕ, collatzAccel^[r] M = t / 2 ^ padicValNat 2 t ∧
    collatz^[k] M = t ∧ 2 ^ k * t ≤ 8 ^ r * M
  /-- The seed is odd. -/
  odd : Odd M
  /-- The seed is not Syracuse-periodic. -/
  not_syrPeriodic : ¬ SyrPeriodic M
  /-- `2^{σ_sd} t < M` (`σ_sd = 66176`). -/
  lower : 2 ^ seedShift * t < M
  /-- `M < 2^H t`. -/
  upper : M < 2 ^ H * t
  /-- `Z_{N_*}(M) > 6/7 + 2^-28`. -/
  lt_weightedCentralSum :
    (tailMargin : ℝ) + (centralSumMargin : ℝ) < weightedCentralSum generationThreshold (M : ℚ)

theorem goodSeedR_iff {t M : ℕ} : GoodSeedR t M ↔ GoodSeedRP seedHeight seedStepBound t M :=
  ⟨fun h => ⟨h.reach, h.odd, h.not_syrPeriodic, h.lower, h.upper, h.lt_weightedCentralSum⟩,
    fun h => ⟨h.reach, h.odd, h.not_syrPeriodic, h.lower, h.upper, h.lt_weightedCentralSum⟩⟩

theorem GoodSeedR.toP {t M : ℕ} (h : GoodSeedR t M) : GoodSeedRP seedHeight seedStepBound t M :=
  goodSeedR_iff.1 h

/-- The density constant `1 / 2^2^e`, with the exponent a parameter. -/
def levelDensityOf (e : ℕ) : ℚ := 1 / 2 ^ 2 ^ e

theorem levelDensity_eq_levelDensityOf : levelDensity = levelDensityOf 353 := rfl

/-- **Form A at log-height `H` and step bound `R`.** Every residue class mod `3^q*` contains an
odd `M` with `2^66176 < M < 2^H` that reaches `1` in at most `R` Syracuse steps. -/
def FormA (H R : ℕ) : Prop :=
  ∀ y : ResidueGroup conductor, ∃ M r : ℕ, Odd M ∧ 2 ^ 66176 < M ∧ M < 2 ^ H ∧ r ≤ R ∧
    collatzAccel^[r] M = 1 ∧ (M : ResidueGroup conductor) = y

end CollatzPosDens.Level
