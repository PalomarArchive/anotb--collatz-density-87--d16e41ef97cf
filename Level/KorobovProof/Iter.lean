module

public import Level.KorobovProof.Step
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# F2: one step with a Bertrand prime, and the iteration (3)

Reconstruction §3, "One step" and "Iteration" (§7 item F2), with real exponents.
`ρ = 1 - 1/n`, `D = n(n+1)/2`, `E_h = 2h/n + (3n-5)/2`.

* `one_step_real`: if `n ≥ 2`, `n² ≤ h = n + m`, `P ≥ 1` and `P^(1/n) ≥ 6n`, there is a natural
  `Y ∈ [P^ρ, 3P^ρ]` with `J_h(P) ≤ F_h P^(E_h) J_m(Y)`, where
  `F_h = h^(2n) n! 3^(n²) + 2 n^h 3^(2n)`. The prime is Mathlib's Bertrand prime in
  `(⌊W/2⌋, 2⌊W/2⌋]`, `W = P^(1/n)`, so `W/2 < p ≤ W`.
* `iter`: for `h = n² + rn` and `P^(ρ^r/n) ≥ 6n`, `J_h(P) ≤ C_r P^(2h - D + Dρ^r)`.
* `Cst_le`: for `120 ≤ n < 3^24` and `r ≤ 3n`, `C_r ≤ 3^(107 n² r)`.

**Deviation.** The prefactor is `C_r = ∏ 3^(2h_i) F_{h_i}` rather than `(16n)^(10hr)`; it is
smaller, and `Cst_le` is the only form G uses.
-/

@[expose] public section

open Finset Real
open scoped Nat

namespace CollatzPosDens.Level.KorobovProof

/-- `ρ = 1 - 1/n`. -/
noncomputable def rho (n : ℕ) : ℝ := 1 - 1 / n

/-- `D = n(n+1)/2`. -/
noncomputable def Dn (n : ℕ) : ℝ := n * (n + 1) / 2

/-- `E_h = 2h/n + (3n-5)/2`. -/
noncomputable def Eh (n h : ℕ) : ℝ := 2 * h / n + (3 * n - 5) / 2

/-- The one-step prefactor. -/
def Fh (n h : ℕ) : ℕ := h ^ (2 * n) * n ! * 3 ^ (n * n) + 2 * n ^ h * 3 ^ (2 * n)

theorem rho_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ rho n := by
  unfold rho
  have : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hn
  linarith

theorem rho_le_one (n : ℕ) : rho n ≤ 1 := by
  unfold rho
  have : (0 : ℝ) ≤ 1 / n := by positivity
  linarith

theorem vinoJ_le_pow (n k X : ℕ) : vinoJ n k X ≤ X ^ (2 * k) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_tuples, ← pow_add]
  exact le_of_eq (by ring_nf)

/-- **One step (2)**, with real exponents. -/
theorem one_step_real {n m P : ℕ} (hn : 2 ≤ n) (hm : n * n ≤ n + m) (hP : 1 ≤ P)
    (hW : (6 * n : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / n)) :
    ∃ Y : ℕ, 1 ≤ Y ∧ (P : ℝ) ^ rho n ≤ Y ∧ (Y : ℝ) ≤ 3 * (P : ℝ) ^ rho n ∧
      (vinoJ n (n + m) P : ℝ) ≤ Fh n (n + m) * (P : ℝ) ^ Eh n (n + m) * vinoJ n m Y := by
  have hx1 : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hx0 : 0 < (P : ℝ) := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by nlinarith
  set W : ℝ := (P : ℝ) ^ ((1 : ℝ) / n)
  have hW0 : 0 < W := rpow_pos_of_pos hx0 _
  have hWpow : ∀ e : ℕ, W ^ e = (P : ℝ) ^ ((e : ℝ) / n) := by
    intro e
    rw [← rpow_natCast, ← rpow_mul hx0.le]
    congr 1
    ring
  have hWn : W ^ n = (P : ℝ) := by
    rw [hWpow, div_self hn0, rpow_one]
  set m0 := ⌊W / 2⌋₊
  have hm0 : 3 * n ≤ m0 := Nat.le_floor (by push_cast; linarith)
  obtain ⟨p, hp, hm0p, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m0 (by omega)
  have hpW : (p : ℝ) ≤ W := by
    have h1 : (p : ℝ) ≤ 2 * m0 := by exact_mod_cast hp2
    have h2 : (m0 : ℝ) ≤ W / 2 := Nat.floor_le (by positivity)
    linarith
  have hpW2 : W / 2 < p := by
    have h1 := Nat.lt_floor_add_one (W / 2)
    have h2 : (m0 : ℝ) + 1 ≤ p := by exact_mod_cast hm0p
    linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnp : n < p := by omega
  have hppow : ∀ e : ℕ, (p : ℝ) ^ e ≤ (P : ℝ) ^ ((e : ℝ) / n) := fun e =>
    (pow_le_pow_left₀ hp0.le hpW e).trans (hWpow e).le
  have hstep := step_count (m := m) (P := P) (by omega) hm1 hp hnp
  -- the class-count parameter `K`
  set K := (((P : ℤ) - 1) / (p : ℤ) ^ n + 1).toNat
  have hK : K ≤ 3 ^ n := by
    have hlt : (P : ℝ) < 2 ^ n * (p : ℝ) ^ n := by
      rw [← mul_pow, ← hWn]
      exact pow_lt_pow_left₀ (by linarith) hW0.le (by omega)
    have hltN : P < 2 ^ n * p ^ n := by exact_mod_cast hlt
    have hpn : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by exact_mod_cast hp.pos) n
    have hdiv : ((P : ℤ) - 1) / (p : ℤ) ^ n < 2 ^ n :=
      Int.ediv_lt_of_lt_mul hpn (by nlinarith)
    have h23 : (2 : ℤ) ^ n ≤ 3 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have : ((P : ℤ) - 1) / (p : ℤ) ^ n + 1 ≤ 3 ^ n := by linarith
    have h3 : ((3 : ℤ) ^ n).toNat = 3 ^ n := by
      rw [show (3 : ℤ) ^ n = ((3 ^ n : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    rw [← h3]
    exact Int.toNat_le_toNat this
  -- the step count, cast to the reals
  set Y := P / p + 1
  have hY1 : 1 ≤ Y := Nat.le_add_left 1 _
  have hxρ : (P : ℝ) / W = (P : ℝ) ^ rho n := by
    rw [rho, rpow_sub hx0, rpow_one]
  have hρ1 : 1 ≤ (P : ℝ) ^ rho n := one_le_rpow hx1 (rho_nonneg (by omega))
  have hYlo : (P : ℝ) ^ rho n ≤ Y := by
    have h1 : P < Y * p := by
      have := Nat.lt_div_mul_add (a := P) hp.pos
      change P < (P / p + 1) * p
      rw [add_mul, one_mul]
      exact this
    have h2 : (P : ℝ) < (Y : ℝ) * p := by exact_mod_cast h1
    rw [← hxρ, div_le_iff₀ hW0]
    nlinarith
  have hYhi : (Y : ℝ) ≤ 3 * (P : ℝ) ^ rho n := by
    have h1 : (P / p) * p ≤ P := Nat.div_mul_le_self P p
    have h2 : ((P / p : ℕ) : ℝ) * p ≤ (P : ℝ) := by exact_mod_cast h1
    have h3 : ((P / p : ℕ) : ℝ) ≤ 2 * ((P : ℝ) / W) := by
      have h4 : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := by rw [le_div_iff₀ hp0]; exact h2
      have h5 : (P : ℝ) / p ≤ 2 * ((P : ℝ) / W) := by
        rw [div_le_iff₀ hp0]
        have := div_mul_cancel₀ (P : ℝ) hW0.ne'
        nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (by linarith : W < 2 * p))
          (div_pos hx0 hW0).le]
      linarith
    have : (Y : ℝ) = ((P / p : ℕ) : ℝ) + 1 := by push_cast [Y]; ring
    rw [this]
    linarith [hxρ ▸ h3]
  refine ⟨Y, hY1, hYlo, hYhi, ?_⟩
  have hstepR : (vinoJ n (n + m) P : ℝ) ≤
      (((n + m) ^ (2 * n) * p ^ (2 * m) * P ^ n * (n ! * p ^ (n * (n - 1) / 2) * K ^ n) +
        2 * (p.choose (n - 1) * (n - 1) ^ (n + m) * p ^ (n + m)) * Y ^ (2 * n) : ℕ) : ℝ) *
        vinoJ n m Y := by exact_mod_cast hstep
  push_cast at hstepR
  -- exponents
  have htri : ((n * (n - 1) / 2 : ℕ) : ℝ) = n * (n - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    norm_num
  have hE1 : (P : ℝ) ^ ((2 * m : ℕ) / (n : ℝ)) * (P : ℝ) ^ (n : ℝ) *
      (P : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℝ) / n) =
      (P : ℝ) ^ Eh n (n + m) := by
    rw [← rpow_add hx0, ← rpow_add hx0, htri]
    congr 1
    unfold Eh
    push_cast
    field_simp
    ring
  have hE2 : (P : ℝ) ^ (((n - 1 + (n + m) : ℕ) : ℝ) / n) * (P : ℝ) ^ (2 * n * rho n) ≤
      (P : ℝ) ^ Eh n (n + m) := by
    rw [← rpow_add hx0]
    refine rpow_le_rpow_of_exponent_le hx1 ?_
    have hcast : ((n - 1 + (n + m) : ℕ) : ℝ) = n - 1 + (n + m) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    have hmR : (n : ℝ) * n ≤ n + m := by exact_mod_cast hm
    rw [hcast]
    unfold Eh rho
    rw [← sub_nonneg]
    have : 2 * ((n + m : ℕ) : ℝ) / n + (3 * n - 5) / 2 -
        ((n - 1 + (n + m)) / n + 2 * n * (1 - 1 / n)) =
        ((n + m : ℝ) - n * n + (n - 1) * (n - 2) / 2) / n := by
      push_cast
      field_simp
      ring
    rw [this]
    apply div_nonneg _ (by positivity)
    nlinarith
  -- term 1
  have hT1 : ((n : ℝ) + m) ^ (2 * n) * (p : ℝ) ^ (2 * m) * (P : ℝ) ^ n *
      ((n ! : ℝ) * (p : ℝ) ^ (n * (n - 1) / 2) * (K : ℝ) ^ n) ≤
      ((n : ℝ) + m) ^ (2 * n) * (n ! : ℝ) * (3 : ℝ) ^ (n * n) * (P : ℝ) ^ Eh n (n + m) := by
    have hKR : (K : ℝ) ^ n ≤ (3 : ℝ) ^ (n * n) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hK) n
    have e1 := hppow (2 * m)
    have e2 := hppow (n * (n - 1) / 2)
    rw [← hE1, ← rpow_natCast (P : ℝ) n]
    calc _ ≤ ((n : ℝ) + m) ^ (2 * n) * (P : ℝ) ^ (((2 * m : ℕ) : ℝ) / n) * (P : ℝ) ^ (n : ℝ) *
          ((n ! : ℝ) * (P : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℝ) / n) * (3 : ℝ) ^ (n * n)) := by
          gcongr
      _ = _ := by ring
  -- term 2
  have hT2 : 2 * ((p.choose (n - 1) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n + m) * (p : ℝ) ^ (n + m)) *
      (Y : ℝ) ^ (2 * n) ≤ 2 * (n : ℝ) ^ (n + m) * (3 : ℝ) ^ (2 * n) * (P : ℝ) ^ Eh n (n + m) := by
    have hc : (p.choose (n - 1) : ℝ) ≤ (p : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.choose_le_pow p (n - 1)
    have hn1 : ((n - 1 : ℕ) : ℝ) ^ (n + m) ≤ (n : ℝ) ^ (n + m) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) _
    have hYp : (Y : ℝ) ^ (2 * n) ≤ (3 : ℝ) ^ (2 * n) * (P : ℝ) ^ (2 * n * rho n) := by
      calc (Y : ℝ) ^ (2 * n) ≤ (3 * (P : ℝ) ^ rho n) ^ (2 * n) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hYhi _
        _ = (3 : ℝ) ^ (2 * n) * (P : ℝ) ^ (2 * n * rho n) := by
            rw [mul_pow, ← rpow_natCast ((P : ℝ) ^ rho n), ← rpow_mul hx0.le]
            push_cast
            ring_nf
    have hpp : (p : ℝ) ^ (n - 1) * (p : ℝ) ^ (n + m) ≤
        (P : ℝ) ^ (((n - 1 + (n + m) : ℕ) : ℝ) / n) := by
      rw [← pow_add]
      exact hppow _
    calc _ ≤ 2 * ((p : ℝ) ^ (n - 1) * (n : ℝ) ^ (n + m) * (p : ℝ) ^ (n + m)) *
          ((3 : ℝ) ^ (2 * n) * (P : ℝ) ^ (2 * n * rho n)) := by gcongr
      _ = 2 * (n : ℝ) ^ (n + m) * (3 : ℝ) ^ (2 * n) *
          ((p : ℝ) ^ (n - 1) * (p : ℝ) ^ (n + m) * (P : ℝ) ^ (2 * n * rho n)) := by ring
      _ ≤ 2 * (n : ℝ) ^ (n + m) * (3 : ℝ) ^ (2 * n) *
          ((P : ℝ) ^ (((n - 1 + (n + m) : ℕ) : ℝ) / n) * (P : ℝ) ^ (2 * n * rho n)) := by gcongr
      _ ≤ 2 * (n : ℝ) ^ (n + m) * (3 : ℝ) ^ (2 * n) * (P : ℝ) ^ Eh n (n + m) := by gcongr
  calc (vinoJ n (n + m) P : ℝ)
      ≤ _ := hstepR
    _ ≤ (((n : ℝ) + m) ^ (2 * n) * (n ! : ℝ) * (3 : ℝ) ^ (n * n) * (P : ℝ) ^ Eh n (n + m) +
          2 * (n : ℝ) ^ (n + m) * (3 : ℝ) ^ (2 * n) * (P : ℝ) ^ Eh n (n + m)) * vinoJ n m Y :=
        mul_le_mul_of_nonneg_right (add_le_add hT1 hT2) (Nat.cast_nonneg _)
    _ = _ := by
        unfold Fh
        push_cast
        ring

/-- The iterated prefactor. -/
noncomputable def Cst (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => Cst n r * 3 ^ (2 * (n * n + (r + 1) * n)) * Fh n (n * n + (r + 1) * n)

theorem Cst_nonneg (n : ℕ) : ∀ r, 0 ≤ Cst n r
  | 0 => by simp [Cst]
  | r + 1 => by
    have := Cst_nonneg n r
    simp only [Cst]
    positivity

/-- **Iteration (3).** -/
theorem iter {n : ℕ} (hn : 2 ≤ n) : ∀ r P : ℕ, 1 ≤ P →
    (6 * n : ℝ) ≤ (P : ℝ) ^ (rho n ^ r / n) →
    (vinoJ n (n * n + r * n) P : ℝ) ≤
      Cst n r * (P : ℝ) ^ (2 * ((n * n + r * n : ℕ) : ℝ) - Dn n + Dn n * rho n ^ r) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hρ0 := rho_nonneg (n := n) (by omega)
  have hρ1 := rho_le_one n
  intro r
  induction r with
  | zero =>
    intro P hP _
    have h1 : (vinoJ n (n * n + 0 * n) P : ℝ) ≤ (P : ℝ) ^ (2 * (n * n + 0 * n)) := by
      exact_mod_cast vinoJ_le_pow n _ P
    simp only [Cst, one_mul, pow_zero, mul_one, sub_add_cancel]
    rw [← rpow_natCast] at h1
    convert h1 using 2
    push_cast
    ring
  | succ r ih =>
    intro P hP hlen
    have hx1 : 1 ≤ (P : ℝ) := by exact_mod_cast hP
    have hx0 : 0 < (P : ℝ) := by linarith
    set m := n * n + r * n
    have hh : n * n + (r + 1) * n = n + m := by ring
    have hW : (6 * n : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / n) := by
      refine hlen.trans (rpow_le_rpow_of_exponent_le hx1 ?_)
      exact div_le_div_of_nonneg_right (pow_le_one₀ hρ0 hρ1) (by positivity)
    obtain ⟨Y, hY1, hYlo, hYhi, hJ⟩ := one_step_real (m := m) hn (by nlinarith) hP hW
    have hY1R : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have hlenY : (6 * n : ℝ) ≤ (Y : ℝ) ^ (rho n ^ r / n) := by
      refine hlen.trans ?_
      calc (P : ℝ) ^ (rho n ^ (r + 1) / n) = ((P : ℝ) ^ rho n) ^ (rho n ^ r / n) := by
            rw [← rpow_mul hx0.le, pow_succ]
            ring_nf
        _ ≤ (Y : ℝ) ^ (rho n ^ r / n) :=
            rpow_le_rpow (rpow_nonneg hx0.le _) hYlo (by positivity)
    have hIH := ih Y hY1 hlenY
    set a : ℝ := 2 * ((m : ℕ) : ℝ) - Dn n + Dn n * rho n ^ r
    have hmR : (n : ℝ) * n ≤ m := by
      have : n * n ≤ m := Nat.le_add_right _ _
      exact_mod_cast this
    have hD : Dn n ≤ n * n := by
      unfold Dn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ n)]
    have ha0 : 0 ≤ a := by
      have : 0 ≤ Dn n * rho n ^ r := mul_nonneg (by unfold Dn; positivity) (pow_nonneg hρ0 _)
      simp only [a]
      linarith
    have ha2 : a ≤ 2 * ((n + m : ℕ) : ℝ) := by
      have : Dn n * rho n ^ r ≤ Dn n := by
        have hD0 : 0 ≤ Dn n := by unfold Dn; positivity
        nlinarith [pow_le_one₀ hρ0 hρ1 (n := r)]
      simp only [a]
      push_cast
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    have hYa : (Y : ℝ) ^ a ≤ (3 : ℝ) ^ (2 * (n + m)) * (P : ℝ) ^ (rho n * a) := by
      calc (Y : ℝ) ^ a ≤ (3 * (P : ℝ) ^ rho n) ^ a :=
            rpow_le_rpow (Nat.cast_nonneg _) hYhi ha0
        _ = (3 : ℝ) ^ a * (P : ℝ) ^ (rho n * a) := by
            rw [mul_rpow (by norm_num) (rpow_nonneg hx0.le _), ← rpow_mul hx0.le]
        _ ≤ (3 : ℝ) ^ (2 * (n + m)) * (P : ℝ) ^ (rho n * a) := by
            gcongr
            rw [← rpow_natCast]
            exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast at ha2 ⊢; linarith)
    have hexp : Eh n (n + m) + rho n * a =
        2 * ((n * n + (r + 1) * n : ℕ) : ℝ) - Dn n + Dn n * rho n ^ (r + 1) := by
      rw [pow_succ]
      simp only [a, Eh, Dn, m]
      generalize rho n ^ r = σ
      unfold rho
      push_cast
      field_simp
      ring
    rw [hh]
    have hF0 : (0 : ℝ) ≤ Fh n (n + m) := Nat.cast_nonneg _
    calc (vinoJ n (n + m) P : ℝ) ≤ Fh n (n + m) * (P : ℝ) ^ Eh n (n + m) * vinoJ n m Y := hJ
      _ ≤ Fh n (n + m) * (P : ℝ) ^ Eh n (n + m) * (Cst n r * (Y : ℝ) ^ a) := by gcongr
      _ ≤ Fh n (n + m) * (P : ℝ) ^ Eh n (n + m) *
          (Cst n r * ((3 : ℝ) ^ (2 * (n + m)) * (P : ℝ) ^ (rho n * a))) := by
          gcongr
          exact Cst_nonneg n r
      _ = Cst n (r + 1) * (P : ℝ) ^ (Eh n (n + m) + rho n * a) := by
          rw [rpow_add hx0]
          simp only [Cst, hh]
          ring
      _ = _ := by rw [hexp, hh]

/-- The prefactor bound used in G. -/
theorem Fh_le {n h : ℕ} (hn : 120 ≤ n) (hn' : n < 3 ^ 24) (hh : h ≤ 4 * (n * n)) :
    Fh n h ≤ 3 ^ (99 * (n * n)) := by
  have h4 : h ≤ 3 ^ 50 := by
    have : n * n < 3 ^ 24 * 3 ^ 24 := Nat.mul_lt_mul'' hn' hn'
    calc h ≤ 4 * (n * n) := hh
      _ ≤ 9 * (3 ^ 24 * 3 ^ 24) := by omega
      _ = 3 ^ 50 := by norm_num
  have t1 : h ^ (2 * n) ≤ 3 ^ (100 * n) := by
    calc h ^ (2 * n) ≤ (3 ^ 50) ^ (2 * n) := Nat.pow_le_pow_left h4 _
      _ = 3 ^ (100 * n) := by rw [← pow_mul]; ring_nf
  have t2 : n ! ≤ 3 ^ (24 * n) := by
    calc n ! ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (3 ^ 24) ^ n := Nat.pow_le_pow_left hn'.le _
      _ = 3 ^ (24 * n) := by rw [← pow_mul]
  have t3 : n ^ h ≤ 3 ^ (96 * (n * n)) := by
    calc n ^ h ≤ (3 ^ 24) ^ h := Nat.pow_le_pow_left hn'.le _
      _ = 3 ^ (24 * h) := by rw [← pow_mul]
      _ ≤ 3 ^ (96 * (n * n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : 124 * n + 2 ≤ 3 * (n * n) := by nlinarith
  calc Fh n h = h ^ (2 * n) * n ! * 3 ^ (n * n) + 2 * n ^ h * 3 ^ (2 * n) := rfl
    _ ≤ 3 ^ (100 * n) * 3 ^ (24 * n) * 3 ^ (n * n) + 3 * 3 ^ (96 * (n * n)) * 3 ^ (2 * n) := by
        gcongr
        norm_num
    _ = 3 ^ (124 * n + n * n) + 3 ^ (96 * (n * n) + 2 * n + 1) := by
        rw [← pow_add, ← pow_add, ← pow_succ']
        ring_nf
    _ ≤ 3 ^ (96 * (n * n) + 124 * n + 1) + 3 ^ (96 * (n * n) + 124 * n + 1) :=
        add_le_add (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
          (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    _ = 3 ^ (96 * (n * n) + 124 * n + 1) * 2 := by ring
    _ ≤ 3 ^ (96 * (n * n) + 124 * n + 1) * 3 := by gcongr; norm_num
    _ = 3 ^ (96 * (n * n) + 124 * n + 2) := by rw [← pow_succ]
    _ ≤ 3 ^ (99 * (n * n)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem Cst_le {n : ℕ} (hn : 120 ≤ n) (hn' : n < 3 ^ 24) :
    ∀ r, r ≤ 3 * n → Cst n r ≤ (3 : ℝ) ^ (107 * (n * n) * r) := by
  intro r
  induction r with
  | zero => intro _; simp [Cst]
  | succ r ih =>
    intro hr
    have hh : n * n + (r + 1) * n ≤ 4 * (n * n) := by nlinarith
    have hF : (Fh n (n * n + (r + 1) * n) : ℝ) ≤ (3 : ℝ) ^ (99 * (n * n)) := by
      exact_mod_cast Fh_le hn hn' hh
    have h3 : (3 : ℝ) ^ (2 * (n * n + (r + 1) * n)) ≤ (3 : ℝ) ^ (8 * (n * n)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [Cst]
    calc Cst n r * 3 ^ (2 * (n * n + (r + 1) * n)) * (Fh n (n * n + (r + 1) * n) : ℝ)
        ≤ (3 : ℝ) ^ (107 * (n * n) * r) * 3 ^ (8 * (n * n)) * 3 ^ (99 * (n * n)) := by
          exact mul_le_mul (mul_le_mul (ih (by omega)) h3 (by positivity) (by positivity)) hF
            (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (107 * (n * n) * (r + 1)) := by
          rw [← pow_add, ← pow_add]
          ring_nf

end CollatzPosDens.Level.KorobovProof
