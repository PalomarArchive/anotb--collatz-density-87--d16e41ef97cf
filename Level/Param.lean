module

public import Level.Final

/-!
# Form A at a parametric height gives the `t = 1` count

* `goodSeedRP_one_of_formA`: `FormA H R` gives a `GoodSeedRP H R 1 M` (the residue field comes
  from `goodSet_nonempty`, so only one class mod `3^q*` is used).
* `density_of_formA_of`: `FormA H R → ` the challenge's joint `t = 1` count with density
  `1 / 2^2^e`, for any `c ≥ covExp` with `3·10^10 R ≤ 693 c`, `5 + c + H ≤ 2^e` and
  `212 + 3H ≤ 2^e`; `density_of_formA` is the case `c = covExp = 2^352`.
* `density_of_formA_korobov`: `FormA (2^(2^118 - 2)) (2^320) → ` density `1 / 2^2^2^118`;
  `density_of_formA_korobov_117`: `FormA (2^(2^117 - 2)) (2^320) → ` density `1 / 2^2^2^117`.

All large exponents enter the arithmetic as variables (`generalize`), so the kernel never
evaluates a power such as `2^2^118`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level

/-- **Bridge from Form A.** Form A at log-height `H` and step bound `R` yields an `r`-step
`1`-good seed of log-height `H` and step bound `R`. -/
theorem goodSeedRP_one_of_formA {H R : ℕ} (hA : FormA H R) : ∃ M : ℕ, GoodSeedRP H R 1 M := by
  obtain ⟨y₀, hy₀⟩ := goodSet_nonempty
  obtain ⟨M, r, hodd, hlow, hup, hr, hreach, hres⟩ := hA y₀
  have hM1 : 1 < M := lt_of_le_of_lt Nat.one_le_two_pow hlow
  obtain ⟨k, hk, hk8⟩ := collatz_iterate_of_collatzAccel_iterate hodd hreach
  have hG : (M : ResidueGroup conductor) ∈ GoodSet := by rw [hres]; exact hy₀
  refine ⟨M, ⟨r, hr, k, ?_, hk, ?_⟩, hodd,
    not_syrPeriodic_of_collatzAccel_iterate_eq_one hM1 hreach, ?_, ?_, ?_⟩
  · simpa using hreach
  · simpa using hk8
  · rw [seedShift_eq, Nat.mul_one]
    exact hlow
  · rw [Nat.mul_one]
    exact hup
  · have h := weightedCentralSum_eq_pullbackDensity (M : ℤ)
    push_cast at h
    rw [h]
    exact hG

/-- **Form A → density, general form.** -/
theorem density_of_formA_of {H R c e : ℕ} (hA : FormA H R) (hc : covExp ≤ c)
    (hcR : 30000000000 * R ≤ 693 * c) (he1 : 5 + c + H ≤ 2 ^ e) (he2 : 212 + 3 * H ≤ 2 ^ e)
    (N : ℕ) :
    ⌊levelDensityOf e * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  obtain ⟨M, hM⟩ := goodSeedRP_one_of_formA hA
  exact density_of_goodSeedRP_one hc hcR he1 he2 hM N

/-- **Form A → density** (`c = covExp = 2^352`): if Form A holds at log-height `H` and step
bound `R` with `3·10^10 R ≤ 693 · 2^352`, `5 + 2^352 + H ≤ 2^e` and `212 + 3H ≤ 2^e`, then for
every `N`, `⌊N / 2^2^e⌋` is at most the number of odd `n < N` reaching `1` within
`⌊10.46 log n⌋` Collatz steps and `⌊3.4881 log n⌋` Syracuse steps. -/
theorem density_of_formA {H R e : ℕ} (hA : FormA H R) (hR : 30000000000 * R ≤ 693 * 2 ^ 352)
    (he1 : 5 + 2 ^ 352 + H ≤ 2 ^ e) (he2 : 212 + 3 * H ≤ 2 ^ e) (N : ℕ) :
    ⌊levelDensityOf e * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  rw [← covExp_def] at hR he1
  exact density_of_formA_of hA le_rfl hR he1 he2 N

/-! ## Instantiation at the Korobov-range height -/

/-- `3·10^10 · 2^320 ≤ 693 · 2^352`. -/
theorem stepBound_le_covExp : 30000000000 * 2 ^ 320 ≤ 693 * 2 ^ 352 := by
  rw [show (352 : ℕ) = 320 + 32 from rfl, pow_add]
  generalize (2 : ℕ) ^ 320 = y
  calc 30000000000 * y ≤ (693 * 2 ^ 32) * y := Nat.mul_le_mul_right _ (by norm_num)
    _ = 693 * (y * 2 ^ 32) := by ring

set_option exponentiation.threshold 512 in
/-- For `a ≥ 353`: `5 + 2^352 + 2^a ≤ 2^(a+2)` and `212 + 3 · 2^a ≤ 2^(a+2)`. -/
theorem exponent_bounds_of_le {a : ℕ} (ha : 353 ≤ a) :
    5 + 2 ^ 352 + 2 ^ a ≤ 2 ^ (a + 2) ∧ 212 + 3 * 2 ^ a ≤ 2 ^ (a + 2) := by
  have hy : (2 : ℕ) ^ 352 * 2 ≤ 2 ^ a := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) ha
  have h8 : (256 : ℕ) ≤ 2 ^ 352 :=
    calc (256 : ℕ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ 352 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [pow_add 2 a 2, show (2 : ℕ) ^ 2 = 4 from rfl]
  generalize (2 : ℕ) ^ a = y at hy ⊢
  generalize (2 : ℕ) ^ 352 = z at hy h8 ⊢
  constructor <;> omega

/-- The two exponent inequalities at `H = 2^(2^118 - 2)`, `e = 2^118`. -/
theorem korobov_exponent_bounds :
    5 + 2 ^ 352 + 2 ^ (2 ^ 118 - 2) ≤ 2 ^ 2 ^ 118 ∧
      212 + 3 * 2 ^ (2 ^ 118 - 2) ≤ 2 ^ 2 ^ 118 := by
  have h := exponent_bounds_of_le (a := 2 ^ 118 - 2) (by norm_num)
  rwa [show 2 ^ 118 - 2 + 2 = 2 ^ 118 by norm_num] at h

/-- The two exponent inequalities at `H = 2^(2^117 - 2)`, `e = 2^117`. -/
theorem korobov_exponent_bounds_117 :
    5 + 2 ^ 352 + 2 ^ (2 ^ 117 - 2) ≤ 2 ^ 2 ^ 117 ∧
      212 + 3 * 2 ^ (2 ^ 117 - 2) ≤ 2 ^ 2 ^ 117 := by
  have h := exponent_bounds_of_le (a := 2 ^ 117 - 2) (by norm_num)
  rwa [show 2 ^ 117 - 2 + 2 = 2 ^ 117 by norm_num] at h

/-- **Form A at Korobov height → density `1 / 2^2^2^118`.** -/
theorem density_of_formA_korobov (hA : FormA (2 ^ (2 ^ 118 - 2)) (2 ^ 320)) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 118 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have h := density_of_formA (e := 2 ^ 118) hA stepBound_le_covExp
    korobov_exponent_bounds.1 korobov_exponent_bounds.2 N
  rw [levelDensityOf] at h
  exact h

/-- **Form A at height `2^(2^117 - 2)` → density `1 / 2^2^2^117`.** -/
theorem density_of_formA_korobov_117 (hA : FormA (2 ^ (2 ^ 117 - 2)) (2 ^ 320)) (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 2 ^ 117 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} := by
  have h := density_of_formA (e := 2 ^ 117) hA stepBound_le_covExp
    korobov_exponent_bounds_117.1 korobov_exponent_bounds_117.2 N
  rw [levelDensityOf] at h
  exact h

end CollatzPosDens.Level
