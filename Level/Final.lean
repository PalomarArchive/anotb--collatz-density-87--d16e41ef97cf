module

public import Level.Defs
public import Level.clock_mninternal
public import Level.bridge
public import Level.lemma3_core
public import Level.lemma3_numeric

/-!
# Removing one exponential level for `t = 1`: final glue

* `three_pow_le_two_pow_mul_ncard_tStar` (T3, unconditional): `3^(6q*) ≤ 2^101 · #T*`.
* `tStar_nonempty`: `T*` is nonempty.
* `density_of_singleTargetSeedHyp` (FINAL): under `SingleTargetSeedHyp`, the challenge's joint
  `t = 1` count holds with density `levelDensity = 1 / 2^2^353`.
* `density_collatz_reaches_one_of_singleTargetSeedHyp`: the ordinary-clock count, likewise.

Together with `not_three_dvd_val_of_mem_tStar` (in `Level/lemma3_core.lean`), the T3 bound says
the hypothesis asks one point of the inverse tree of `1` to land in a set of residues of
explicit positive density that is not all residues.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level

/-- Arithmetic step of the T3 glue, stated for variables so that the kernel never evaluates
`3 ^ (conductor + tsLen)`: `1/1024 ≤ m`, `m 3^Q ≤ (5/4) W n` and `(5/4) W 1024 ≤ 2^101` give
`3^Q ≤ 2^101 n`. -/
theorem three_pow_le_two_pow_mul_of_wordMass {Q n : ℕ} {m W : ℝ} (hm : 1 / 1024 ≤ m)
    (hcore : m * (3 : ℝ) ^ Q ≤ (5 / 4) * W * n) (hW : (5 / 4) * W * 1024 ≤ 2 ^ 101) :
    3 ^ Q ≤ 2 ^ 101 * n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hreal : (3 : ℝ) ^ Q ≤ 2 ^ 101 * n :=
    calc (3 : ℝ) ^ Q = 1024 * ((1 / 1024) * (3 : ℝ) ^ Q) := by ring
      _ ≤ 1024 * (m * (3 : ℝ) ^ Q) := by gcongr
      _ ≤ 1024 * ((5 / 4) * W * n) := by gcongr
      _ = ((5 / 4) * W * 1024) * n := by ring
      _ ≤ 2 ^ 101 * n := by gcongr
  exact_mod_cast hreal

/-- `3^Q ≤ 2^101 n` forces `n ≠ 0` (stated for variables, as above). -/
theorem ne_zero_of_three_pow_le_two_pow_mul {Q n : ℕ} (h : 3 ^ Q ≤ 2 ^ 101 * n) : n ≠ 0 := by
  rintro rfl
  rw [Nat.mul_zero, Nat.le_zero] at h
  exact pow_ne_zero Q (by norm_num) h

/-- **(T3) Density of `T*`**: at least a `2^-101` fraction of all residues mod `3^(6q*)`. -/
theorem three_pow_le_two_pow_mul_ncard_tStar :
    3 ^ (conductor + tsLen) ≤ 2 ^ 101 * TStar.ncard := by
  have hcore := wordMassOf_mul_le_ncard_tStarOf (hi := tsDegHi) goodSet_nonempty
    four_mul_three_pow_le_two_pow_tsDegLo
  have hm := inv_1024_le_wordMassOf chebyshev_tsHalfWidth
  rw [← tsDegLo.eq_1, ← tsDegHi.eq_1] at hm
  exact three_pow_le_two_pow_mul_of_wordMass hm hcore window_mul_le

/-- `T*` is nonempty (corollary of the density bound). -/
theorem tStar_nonempty : TStar.Nonempty :=
  Set.nonempty_of_ncard_ne_zero
    (ne_zero_of_three_pow_le_two_pow_mul three_pow_le_two_pow_mul_ncard_tStar)

/-- **(FINAL)** Under the single-target seed hypothesis, the joint `t = 1` count holds with
density `1 / 2^2^353`. -/
theorem density_of_singleTargetSeedHyp (h : SingleTargetSeedHyp) (N : ℕ) :
    ⌊levelDensity * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  obtain ⟨t', r', hodd, h1, hlt, hr', hreach, hT⟩ := h
  obtain ⟨M, hM⟩ := exists_goodSeedR_one_of_mem_tStar hodd h1 hlt hr' hreach hT
  exact density_of_goodSeedR_one hM N

/-- **(FINAL, ordinary clock)** The `positive_density_collatz_reaches_one` count with density
`1 / 2^2^353`, under the single-target seed hypothesis. -/
theorem density_collatz_reaches_one_of_singleTargetSeedHyp (h : SingleTargetSeedHyp)
    (N : ℕ) :
    ⌊levelDensity * N⌋₊ ≤
      #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} := by
  refine (density_of_singleTargetSeedHyp h N).trans (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1⟩

end CollatzPosDens.Level
