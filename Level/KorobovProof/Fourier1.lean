module

public import Level.KorobovProof.Phase
public import Level.KorobovProof.OpBound

/-!
# The exact rational Fourier lemma on one axis, and on a box

Blueprint milestone B (reconstruction §2 and §7, items B1 and B2).

* `card_filter_mod_le`: a residue class modulo `Q` meets an interval of length `U` in at most
  `(U - 1) / Q + 1 = ⌈U / Q⌉` points (for `U ≥ 1`).
* `opBound_rational_Ico` (B1, core): for `a` coprime to `Q ≥ 1`, the kernel `ex (a v w / Q)` on
  `[v₀, v₀ + U) × [w₀, w₀ + U')` has squared operator constant `Q ⌈U/Q⌉ ⌈U'/Q⌉`. Proof: group the
  columns by residue (Cauchy–Schwarz), Plancherel on `ℤ/Q`, replicate on the rows.
* `opBound_axis` (B1): on `Icc lo hi`, with `hi + 1 - lo ≤ U`, the constant
  `min U (√Q + U/√Q)`.
* `opBound_box` (B2): on `∏_j Icc (lo j) (hi j)`, the kernel `∏_j ex (a_j v_j w_j / Q_j)` has
  constant `∏_j min U_j (√Q_j + U_j/√Q_j)`.

Intervals are intervals of naturals; all parameters are variables.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.KorobovProof

/-- A residue class meets `[lo, lo + U)` in at most `(U - 1) / Q + 1` points. -/
theorem card_filter_mod_le (lo U : ℕ) {Q : ℕ} (hQ : 0 < Q) (s : ℕ) :
    #{x ∈ Ico lo (lo + U) | x % Q = s} ≤ (U - 1) / Q + 1 := by
  have h := card_le_card_of_injOn (fun x => (x - lo) / Q)
    (s := {x ∈ Ico lo (lo + U) | x % Q = s}) (t := range ((U - 1) / Q + 1)) ?_ ?_
  · simpa using h
  · intro x hx
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro x hx y hy hxy
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    have hmx := Nat.div_add_mod (x - lo) Q
    have hmy := Nat.div_add_mod (y - lo) Q
    have hrx := Nat.mod_lt (x - lo) hQ
    have hry := Nat.mod_lt (y - lo) hQ
    rw [hxy] at hmx
    generalize Q * ((y - lo) / Q) = M at hmx hmy
    have hmod : x ≡ y [MOD Q] := hx.2.trans hy.2.symm
    refine Nat.ModEq.eq_of_abs_lt hmod ?_
    rw [abs_sub_lt_iff]
    omega

/-- `ex (a v w / Q)` depends only on `v % Q` and `w % Q`. -/
theorem ex_rat_mod {Q : ℕ} (a : ℤ) (v w : ℕ) :
    ex ((a : ℝ) / Q * v * w) = ex (a * (v % Q : ℕ) * (w % Q : ℕ) / Q) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have key : ∀ qv rv qw rw : ℕ, ex ((a : ℝ) / Q * ((Q * qv + rv : ℕ) : ℝ) * ((Q * qw + rw : ℕ) : ℝ))
      = ex (a * rv * rw / Q) := by
    intro qv rv qw rw
    rw [show (a : ℝ) / Q * ((Q * qv + rv : ℕ) : ℝ) * ((Q * qw + rw : ℕ) : ℝ) =
        a * rv * rw / Q + ((a * (Q * qv * qw + qv * rw + rv * qw) : ℤ) : ℝ) by
      push_cast; field_simp; ring, ex_add_int]
  conv_lhs => rw [← Nat.div_add_mod v Q, ← Nat.div_add_mod w Q]
  exact key _ _ _ _
/-- **B1, core.** The rational kernel on two intervals. -/
theorem opBound_rational_Ico {Q : ℕ} (hQ : 0 < Q) {a : ℤ} (ha : IsCoprime a (Q : ℤ))
    (v₀ U w₀ U' : ℕ) :
    OpBound (Ico v₀ (v₀ + U)) (Ico w₀ (w₀ + U')) (fun v w => ex ((a : ℝ) / Q * v * w))
      (Real.sqrt (Q * ((U - 1) / Q + 1 : ℕ) * ((U' - 1) / Q + 1 : ℕ))) := by
  intro f
  set V := Ico v₀ (v₀ + U)
  set W := Ico w₀ (w₀ + U')
  set m : ℕ := (U - 1) / Q + 1
  set m' : ℕ := (U' - 1) / Q + 1
  set F : ℕ → ℂ := fun r => ∑ w ∈ W with w % Q = r, f w
  set G : ℕ → ℂ := fun s => ∑ r ∈ range Q, ex (a * s * r / Q) * F r
  have hmaps : ∀ x ∈ (Set.univ : Set ℕ), x % Q ∈ range Q := fun x _ => mem_range.2 (Nat.mod_lt _ hQ)
  have hKf : ∀ v : ℕ, ∑ w ∈ W, ex ((a : ℝ) / Q * v * w) * f w = G (v % Q) := by
    intro v
    rw [← sum_fiberwise_of_maps_to (g := (· % Q)) (t := range Q) fun w _ => hmaps w trivial]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [ex_rat_mod, (mem_filter.1 hw).2]
  have hF : ∀ r, ‖F r‖ ^ 2 ≤ m' * ∑ w ∈ W with w % Q = r, ‖f w‖ ^ 2 := by
    intro r
    refine (norm_sum_sq_le _ _).trans ?_
    gcongr
    exact_mod_cast card_filter_mod_le w₀ U' hQ r
  calc ∑ v ∈ V, ‖∑ w ∈ W, ex ((a : ℝ) / Q * v * w) * f w‖ ^ 2
      = ∑ v ∈ V, ‖G (v % Q)‖ ^ 2 := by simp only [hKf]
    _ = ∑ s ∈ range Q, ∑ v ∈ V with v % Q = s, ‖G (v % Q)‖ ^ 2 :=
        (sum_fiberwise_of_maps_to (fun v _ => hmaps v trivial) _).symm
    _ = ∑ s ∈ range Q, (#{v ∈ V | v % Q = s} : ℝ) * ‖G s‖ ^ 2 := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ range Q, (m : ℝ) * ‖G s‖ ^ 2 := by
        gcongr with s
        exact_mod_cast card_filter_mod_le v₀ U hQ s
    _ = m * (Q * ∑ r ∈ range Q, ‖F r‖ ^ 2) := by rw [← mul_sum, plancherel hQ ha]
    _ ≤ m * (Q * ∑ r ∈ range Q, m' * ∑ w ∈ W with w % Q = r, ‖f w‖ ^ 2) := by
        gcongr with r
        exact hF r
    _ = Q * m * m' * ∑ w ∈ W, ‖f w‖ ^ 2 := by
        rw [← mul_sum, sum_fiberwise_of_maps_to fun w _ => hmaps w trivial]
        ring
    _ = _ := by
        rw [Real.sq_sqrt (by positivity)]

theorem Icc_eq_Ico_add (lo hi : ℕ) : Icc lo hi = Ico lo (lo + (hi + 1 - lo)) := by
  ext x
  simp only [mem_Icc, mem_Ico]
  omega

/-- **B1.** One axis on `Icc lo hi`, of length `hi + 1 - lo ≤ U`, with
`B(U, Q) = min U (√Q + U/√Q)`. -/
theorem opBound_axis {Q : ℕ} (hQ : 0 < Q) {a : ℤ} (ha : IsCoprime a (Q : ℤ)) (lo hi : ℕ)
    {U : ℝ} (hU : ((hi + 1 - lo : ℕ) : ℝ) ≤ U) :
    OpBound (Icc lo hi) (Icc lo hi) (fun v w => ex ((a : ℝ) / Q * v * w))
      (min U (Real.sqrt Q + U / Real.sqrt Q)) := by
  set L := hi + 1 - lo
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hcard : #(Icc lo hi) = L := by simp [L]
  refine OpBound.min ?_ ?_
  · refine OpBound.trivial (fun v w => (norm_ex _).le) ?_
    rw [hcard, ← sq]
    exact pow_le_pow_left₀ hL0 hU 2
  · rw [Icc_eq_Ico_add]
    have h := opBound_rational_Ico hQ ha lo L lo L
    refine h.mono (Real.sqrt_nonneg _) ?_
    set m : ℕ := (L - 1) / Q + 1
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQr
    have hm : (Q : ℝ) * m ≤ Q + L := by
      have : Q * m ≤ Q + L := by
        have := Nat.mul_div_le (L - 1) Q
        simp only [m, mul_add, mul_one]
        generalize Q * ((L - 1) / Q) = M at *
        omega
      exact_mod_cast this
    rw [show (Q : ℝ) * m * m = (Real.sqrt Q * m) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hQr.le]; ring, Real.sqrt_sq (by positivity)]
    have h1 : Real.sqrt Q * m ≤ Real.sqrt Q + L / Real.sqrt Q := by
      refine le_of_mul_le_mul_right ?_ hsQ
      rw [add_mul, div_mul_cancel₀ _ hsQ.ne', mul_right_comm, Real.mul_self_sqrt hQr.le]
      exact hm
    have h2 : (L : ℝ) / Real.sqrt Q ≤ U / Real.sqrt Q := div_le_div_of_nonneg_right hU hsQ.le
    linarith

/-- **B2.** The coordinatewise product on a box `∏_j Icc (lo j) (hi j)`. -/
theorem opBound_box {n : ℕ} (Q : Fin n → ℕ) (hQ : ∀ j, 0 < Q j) (a : Fin n → ℤ)
    (ha : ∀ j, IsCoprime (a j) (Q j : ℤ)) (lo hi : Fin n → ℕ) (U : Fin n → ℝ)
    (hU : ∀ j, ((hi j + 1 - lo j : ℕ) : ℝ) ≤ U j) :
    OpBound (Fintype.piFinset fun j => Icc (lo j) (hi j))
      (Fintype.piFinset fun j => Icc (lo j) (hi j))
      (fun v w => ∏ j, ex ((a j : ℝ) / Q j * v j * w j))
      (∏ j, min (U j) (Real.sqrt (Q j) + U j / Real.sqrt (Q j))) :=
  OpBound.pi _ _ (fun j (v w : ℕ) => ex ((a j : ℝ) / Q j * v * w)) _
    fun j => opBound_axis (hQ j) (ha j) (lo j) (hi j) (hU j)

end CollatzPosDens.Level.KorobovProof
