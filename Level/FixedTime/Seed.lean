module

public import Level.FormA.Elementary

/-!
# Fixed binary time: the elementary seed at a general conductor

`FormAq q H R` is `FormA` with the conductor `q*` replaced by `q` (the existing
`FormA` is hard-wired to `conductor`). `hit_of_windowBound` is already stated for general `q`.

`formAq_elementary_of` generalizes `formA_elementary_of` (`Level/FormA/Elementary.lean`) from
`ℓ ≥ 2^155 - 1`, 145 van der Corput levels, to `ℓ ≥ 2^a - 1` and `i ≤ a - 2` levels: after `i`
levels the saving is `2^(a-1-i)`, the coverage is `ℓ + 2 + i(ℓ+1) + 2^(a-i) - 2^a - 2^(a-1)`,
and the criterion is `q + 2 ≤ (2^(a-1-i) - 2)(s - 2)`. At `a = 155`, `i = 145` this is exactly
`formA_elementary_of` (`2^10 = 1024`, `2^9 - 2 = 510`). The proof is the same, with
`winLe_schedule_gen` in place of `winLe_schedule`.

For the rows: `a = 115`, `i = 100` (row B, conductor `2^121.58`) and `a = 116`, `i = 100`
(row A, conductor `2^122.12`); the admissible ranges are `i ∈ [98, 107]` and `[72, 108]`.
-/

@[expose] public section

open Finset Real

namespace CollatzPosDens.Level.FixedTime

open DesignP

/-- **Form A at conductor `q`.** Every residue class mod `3^q` contains an odd `M` with
`2^66176 < M < 2^H` that reaches `1` in at most `R` Syracuse steps. -/
def FormAq (q H R : ℕ) : Prop :=
  ∀ y : ResidueGroup q, ∃ M r : ℕ, Odd M ∧ 2 ^ 66176 < M ∧ M < 2 ^ H ∧ r ≤ R ∧
    collatzAccel^[r] M = 1 ∧ (M : ResidueGroup q) = y

/-- **The schedule, general `a`.** After `i ≤ a - 2` levels: saving `2^(a-1-i)` at every
conductor `t ≥ 2` with `t + 2^a + 2^(a-1) ≤ ℓ + 2 + i(ℓ+1) + 2^(a-i)`. -/
theorem winLe_schedule_gen {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 2 ^ a ≤ ℓ + 1) (i : ℕ) (hi : i + 2 ≤ a) :
    ∀ t, 2 ≤ t → t + 2 ^ a + 2 ^ (a - 1) ≤ ℓ + 2 + i * (ℓ + 1) + 2 ^ (a - i) →
      WinLe t (2 * 3 ^ ℓ) (2 * 3 ^ (ℓ + 1 - 2 ^ (a - 1 - i))) := by
  have h55 : (2 : ℕ) ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  induction i with
  | zero =>
    intro t ht2 ht a' ha' x₀ n _
    refine (norm_window_le_period ht2 ha' x₀ n).trans ?_
    simp only [Nat.sub_zero, zero_mul, add_zero] at ht ⊢
    have h : t - 1 ≤ ℓ + 1 - 2 ^ (a - 1) := by
      generalize (2 : ℕ) ^ a = Z at ht h55 hℓ
      generalize (2 : ℕ) ^ (a - 1) = Y at ht h55 ⊢
      omega
    have : (3 : ℝ) ^ (t - 1) ≤ 3 ^ (ℓ + 1 - 2 ^ (a - 1)) := pow_le_pow_right₀ (by norm_num) h
    linarith
  | succ i ih =>
    intro t ht2 ht
    have hy1 : (2 : ℕ) ^ (a - 1 - i) = 2 * 2 ^ (a - 2 - i) := by
      rw [← pow_succ']
      congr 1
      omega
    have hy2 : (2 : ℕ) ^ (a - i) = 2 * 2 ^ (a - 1 - i) := by
      rw [← pow_succ']
      congr 1
      omega
    have hyle : 2 ^ (a - 1 - i) ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hP : (i + 1) * (ℓ + 1) = i * (ℓ + 1) + (ℓ + 1) := by ring
    have hcase : (i = 0 ∧ i * (ℓ + 1) = 0 ∧ 2 ^ (a - i) = 2 ^ a) ∨ ℓ + 1 ≤ i * (ℓ + 1) := by
      rcases Nat.eq_zero_or_pos i with h | h
      · left
        subst h
        simp
      · right
        exact Nat.le_mul_of_pos_left _ h
    rw [show a - 1 - (i + 1) = a - 2 - i by omega]
    rw [show a - (i + 1) = a - 1 - i by omega] at ht
    have ih' := ih (by omega)
    refine winLe_step (T := ℓ + 2 + i * (ℓ + 1) + 2 ^ (a - i) - 2 ^ a - 2 ^ (a - 1))
      (c := 2 ^ (a - 2 - i)) ?_ ?_ ?_ ht2 ?_
    · generalize (2 : ℕ) ^ (a - i) = A at hy2 hcase ⊢
      generalize (2 : ℕ) ^ (a - 1 - i) = B at hy1 hy2 hyle
      generalize (2 : ℕ) ^ (a - 2 - i) = C at hy1 ⊢
      generalize (2 : ℕ) ^ a = Z at hℓ h55 hcase ⊢
      generalize (2 : ℕ) ^ (a - 1) = Y at h55 hyle ⊢
      generalize i * (ℓ + 1) = P at hcase ⊢
      omega
    · generalize (2 : ℕ) ^ (a - 1 - i) = B at hy1 hyle
      generalize (2 : ℕ) ^ (a - 2 - i) = C at hy1 ⊢
      generalize (2 : ℕ) ^ a = Z at hℓ h55
      generalize (2 : ℕ) ^ (a - 1) = Y at h55 hyle
      omega
    · intro t' h1 h2
      rw [← hy1]
      refine ih' t' h1 ?_
      generalize (2 : ℕ) ^ (a - i) = A at hy2 hcase h2 ⊢
      generalize (2 : ℕ) ^ (a - 1 - i) = B at hy1 hy2 hyle
      generalize (2 : ℕ) ^ a = Z at hℓ h55 hcase h2 ⊢
      generalize (2 : ℕ) ^ (a - 1) = Y at h55 hyle h2 ⊢
      generalize i * (ℓ + 1) = P at hcase h2 ⊢
      omega
    · rw [hP] at ht
      generalize (2 : ℕ) ^ (a - i) = A at hy2 hcase ⊢
      generalize (2 : ℕ) ^ (a - 1 - i) = B at hy1 hy2 hyle ht
      generalize (2 : ℕ) ^ (a - 2 - i) = C at hy1 ⊢
      generalize (2 : ℕ) ^ a = Z at hℓ h55 hcase ht ⊢
      generalize (2 : ℕ) ^ (a - 1) = Y at h55 hyle ht ⊢
      generalize i * (ℓ + 1) = P at hcase ht ⊢
      omega

/-- **Block bound `δ = 3^(1 - K)`**, `K = 2^(a-1-i)`, at every conductor `2 ≤ t ≤ T`, for
`T + 2^a + 2^(a-1) ≤ ℓ + 2 + i (ℓ + 1) + 2^(a-i)`. -/
theorem gen_windowBound {a i ℓ T t : ℕ} (ha : 2 ≤ a) (hi : i + 2 ≤ a) (hℓ : 2 ^ a ≤ ℓ + 1)
    (hT : T + 2 ^ a + 2 ^ (a - 1) ≤ ℓ + 2 + i * (ℓ + 1) + 2 ^ (a - i)) (ht : 2 ≤ t)
    (htT : t ≤ T) : WindowBound t (2 * 3 ^ ℓ) (1 / 3 ^ (2 ^ (a - 1 - i) - 1)) := by
  apply WinLe.windowBound
  have h := winLe_schedule_gen ha hℓ i hi t ht (by omega)
  refine h.mono (le_of_eq ?_)
  have hK1 : 1 ≤ 2 ^ (a - 1 - i) := Nat.one_le_two_pow
  have hKa : 2 ^ (a - 1 - i) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (a - 1 - i) = K at hK1 hKa ⊢
  have hKℓ : K ≤ ℓ + 1 := hKa.trans hℓ
  have e : (3 : ℝ) ^ ℓ = 3 ^ (ℓ + 1 - K) * 3 ^ (K - 1) := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [e]
  field_simp

/-- **Criterion.** `(3 · 3^(1-K))^(s-2) < L / (6·3^q)` from `q + 2 ≤ (K - 2)(s - 2)`. -/
theorem gen_crit {K ℓ q s : ℕ} (hK : 2 ≤ K) (hs : q + 2 ≤ (K - 2) * (s - 2)) :
    (3 * (1 / 3 ^ (K - 1) : ℝ)) ^ (s - 2) < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
  have h3 : (3 * (1 / 3 ^ (K - 1) : ℝ)) = 1 / 3 ^ (K - 2) := by
    rw [show K - 1 = K - 2 + 1 by omega, pow_succ']
    field_simp
  calc (3 * (1 / 3 ^ (K - 1) : ℝ)) ^ (s - 2) = 1 / 3 ^ ((K - 2) * (s - 2)) := by
        rw [h3, div_pow, one_pow, ← pow_mul]
    _ ≤ 1 / 3 ^ (q + 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hs)
    _ < ((2 * 3 ^ ℓ : ℕ) : ℝ) / (6 * 3 ^ q) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add]
        have h1 : (1 : ℝ) ≤ 3 ^ ℓ := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℝ) < 3 ^ q := by positivity
        push_cast
        nlinarith

/-- **Form A at conductor `q` from a uniform window bound** (`formA_of_windowBound` with
`conductor` replaced by `q`). -/
theorem formAq_of_windowBound {q s L H R : ℕ} {δ : ℝ} (hs : 3 ≤ s) (hL6 : 6 ∣ L)
    (hLQ : L ≤ 2 * 3 ^ (q + s - 1)) (hδ : 0 ≤ δ)
    (hW : ∀ t, 3 ≤ t → t ≤ q + s - 1 → WindowBound t L δ)
    (hcrit : (3 * δ) ^ (s - 2) < (L : ℝ) / (6 * 3 ^ q))
    (hH : (s + 1) * L ≤ H) (hR : s ≤ R) (hlow : 66176 + 2 * s < s * L) : FormAq q H R := by
  intro y
  refine hit_of_windowBound (fun _ => δ) (by omega) hL6 hLQ (fun _ => hδ) ?_ ?_ hH hR hlow y
  · intro m hm t ht1 ht2
    rw [mem_Icc] at hm
    exact hW t (by omega) (by omega)
  · rwa [prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Form A at conductor `q`, elementary route, general parameters.** -/
theorem formAq_elementary_of {a i q ℓ s H R : ℕ} (ha : 2 ≤ a) (hi : i + 2 ≤ a)
    (hℓ : 2 ^ a ≤ ℓ + 1) (hs3 : 3 ≤ s)
    (hcov : q + s - 1 + 2 ^ a + 2 ^ (a - 1) ≤ ℓ + 2 + i * (ℓ + 1) + 2 ^ (a - i))
    (hcrit : q + 2 ≤ (2 ^ (a - 1 - i) - 2) * (s - 2)) (hℓQ : ℓ ≤ q + s - 1)
    (hH : (s + 1) * (2 * 3 ^ ℓ) ≤ H) (hR : s ≤ R) (hlow : 16544 < s) : FormAq q H R := by
  have hℓ1 : 1 ≤ ℓ := by
    have : (2 : ℕ) ≤ 2 ^ a := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hK : 2 ≤ 2 ^ (a - 1 - i) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a - 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine formAq_of_windowBound (L := 2 * 3 ^ ℓ) (δ := 1 / 3 ^ (2 ^ (a - 1 - i) - 1)) hs3 ?_ ?_
    (by positivity) ?_ (gen_crit hK hcrit) hH hR ?_
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact ⟨3 ^ m, by ring⟩
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hℓQ)
  · intro t ht1 ht2
    exact gen_windowBound ha hi hℓ (T := q + s - 1) hcov (by omega) ht2
  · have h3 : 3 ≤ 3 ^ ℓ := Nat.le_self_pow (by omega) 3
    have := Nat.mul_le_mul_left s h3
    nlinarith

/-- The height inequality with `y` a variable: for `2^b + 1 ≤ 2^(b+1)` and `b + 4 ≤ 6y`,
`(2^b + 1) · 2 · 3^(16 y) ≤ 2^(32 y - 2)`, via `3^16 < 2^26`. -/
theorem height_of {b y : ℕ} (hby : b + 4 ≤ 6 * y) :
    (2 ^ b + 1) * (2 * 3 ^ (16 * y)) ≤ 2 ^ (32 * y - 2) := by
  have h1 : (3 : ℕ) ^ (16 * y) ≤ 2 ^ (26 * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) y
  have h2 : (2 : ℕ) ^ b + 1 ≤ 2 ^ (b + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := b)
    omega
  calc (2 ^ b + 1) * (2 * 3 ^ (16 * y)) ≤ 2 ^ (b + 1) * (2 * 2 ^ (26 * y)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_left 2 h1)
    _ = 2 ^ (b + 2 + 26 * y) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (32 * y - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(2^115 + 1) · 2 · 3^(2^115) ≤ 2^(2^116 - 2)` (`height_of` at `y = 2^111`). -/
theorem height_115 : (2 ^ 115 + 1) * (2 * 3 ^ 2 ^ 115) ≤ 2 ^ (2 ^ 116 - 2) := by
  have h115 : (2 : ℕ) ^ 115 = 16 * 2 ^ 111 := by norm_num
  have h116 : (2 : ℕ) ^ 116 = 32 * 2 ^ 111 := by norm_num
  have h := height_of (b := 115) (y := 2 ^ 111) (by norm_num)
  rw [← h115, ← h116] at h
  exact h

/-- `(2^116 + 1) · 2 · 3^(2^116) ≤ 2^(2^117 - 2)` (`height_of` at `y = 2^112`). -/
theorem height_116 : (2 ^ 116 + 1) * (2 * 3 ^ 2 ^ 116) ≤ 2 ^ (2 ^ 117 - 2) := by
  have h116 : (2 : ℕ) ^ 116 = 16 * 2 ^ 112 := by norm_num
  have h117 : (2 : ℕ) ^ 117 = 32 * 2 ^ 112 := by norm_num
  have h := height_of (b := 116) (y := 2 ^ 112) (by norm_num)
  rw [← h116, ← h117] at h
  exact h

end CollatzPosDens.Level.FixedTime
