module

public import Level.FormA.Korobov
public import Mathlib.Algebra.Order.Chebyshev

/-!
# 3-adic van der Corput for sums of `e3 t (a 2^x)`

* `WinLe t L B`: every window of length `≤ L` (any start, any unit `a`) has `‖S‖ ≤ B`.
* `orderOf_two`: `2` has order `2·3^n` in `ZMod (3^(n+1))`.
* `norm_window_le_period` (trivial base): `‖S‖ ≤ 2·3^(t-1)` for `t ≥ 2` and any length, since
  full periods cancel (`sum_full_period`).
* `vdc_core`: Weyl differencing with shifts `h D`, `h < H`:
  `H^2 ‖∑_{x<n} z x‖^2 ≤ (n + (H-1) D) ‖∑_{h,h'<H} cor z n D h h'‖`.
* `lemmaC` (van der Corput step): with `D = 2·3^k`, `H = 3^j`, `j + k + 2 ≤ t`,
  `2·3^(j+k) ≤ L`, and `WinLe t' L B'` for all `2 ≤ t' ≤ t - k - 1`, every `B ≥ 0` with
  `2 L (L + 3^j B') ≤ 3^j B^2` gives `WinLe t L B`.

In `lemmaC` the shift differences `d = h' - h` satisfy `1 ≤ d < 3^j`, so
`2^(dD) - 1 = 3^e w` with `3 ∤ w` and `k + 1 ≤ e ≤ t - 2` (`three_pow_dvd_two_pow_sub_one`
and the order of `2`). The correlation is then a window sum at conductor `t - e ∈ [2, t-k-1]`.
Choosing `H ≤ 3^(t-k-2)` means no difference reaches conductor `≤ 1`, so there is no
"bad pair" count.
-/

@[expose] public section

open Finset Complex ComplexConjugate

namespace CollatzPosDens.Level.DesignP

/-- All windows of length `≤ L` at conductor `3^t` are bounded by `B`. -/
def WinLe (t L : ℕ) (B : ℝ) : Prop :=
  ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → ∀ x₀ n : ℕ, n ≤ L →
    ‖∑ x ∈ Finset.Ico x₀ (x₀ + n), e3 t (a * 2 ^ x)‖ ≤ B

theorem WinLe.mono {t L : ℕ} {B B' : ℝ} (h : WinLe t L B) (hB : B ≤ B') : WinLe t L B' :=
  fun a ha x₀ n hn => (h a ha x₀ n hn).trans hB

theorem WinLe.windowBound {t L : ℕ} {δ : ℝ} (h : WinLe t L (δ * L)) : WindowBound t L δ :=
  fun a ha x₀ => h a ha x₀ L le_rfl

/-! ## The order of `2` and the trivial bound -/

/-- **O1.** `2` has order `2·3^n` in `ZMod (3^(n+1))`. -/
theorem orderOf_two (n : ℕ) : orderOf (2 : ZMod (3 ^ (n + 1))) = 2 * 3 ^ n := by
  rw [orderOf_eq_iff (by positivity)]
  refine ⟨?_, fun m hm hm0 => two_pow_ne_one hm0 hm⟩
  have h := three_pow_dvd_two_pow_sub_one n
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ (2 * 3 ^ n) - 1) (3 ^ (n + 1))).2
    (by exact_mod_cast h)
  push_cast at h0
  exact sub_eq_zero.1 h0

/-- **Trivial base.** For `t ≥ 2` every window has `‖S‖ ≤ 2·3^(t-1)`: the full periods
cancel and the remainder is shorter than a period. -/
theorem norm_window_le_period {t : ℕ} (ht : 2 ≤ t) {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (x₀ n : ℕ) :
    ‖∑ x ∈ Ico x₀ (x₀ + n), e3 t (a * 2 ^ x)‖ ≤ 2 * 3 ^ (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have hP : 0 < 3 * (2 * 3 ^ m) := by positivity
  have hn : x₀ + n = x₀ + n / (3 * (2 * 3 ^ m)) * (3 * (2 * 3 ^ m)) + n % (3 * (2 * 3 ^ m)) := by
    have := Nat.div_add_mod' n (3 * (2 * 3 ^ m))
    omega
  rw [hn, ← sum_Ico_consecutive _ (Nat.le_add_right x₀ _) (Nat.le_add_right _ _),
    sum_Ico_mul_eq, sum_eq_zero (fun j _ => sum_full_period m ha _), zero_add]
  calc _ ≤ ∑ x ∈ Ico (x₀ + n / (3 * (2 * 3 ^ m)) * (3 * (2 * 3 ^ m)))
          (x₀ + n / (3 * (2 * 3 ^ m)) * (3 * (2 * 3 ^ m)) + n % (3 * (2 * 3 ^ m))),
          ‖e3 (m + 2) (a * 2 ^ x)‖ := norm_sum_le _ _
    _ = ((n % (3 * (2 * 3 ^ m)) : ℕ) : ℝ) := by
        rw [sum_congr rfl fun x _ => norm_e3 _ _, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
          Nat.add_sub_cancel_left]
    _ ≤ 2 * 3 ^ (m + 2 - 1) := by
        have h1 : n % (3 * (2 * 3 ^ m)) ≤ 2 * 3 ^ (m + 1) := by
          have := Nat.mod_lt n hP
          rw [pow_succ]
          omega
        rw [show m + 2 - 1 = m + 1 by omega]
        exact_mod_cast h1

/-! ## Weyl differencing -/

/-- Correlation of `z` on `[0, n)` between the shifts `h D` and `h' D`. -/
noncomputable def cor (z : ℕ → ℂ) (n D h h' : ℕ) : ℂ :=
  ∑ x ∈ range n, ∑ x' ∈ range n, if x + h * D = x' + h' * D then z x * conj (z x') else 0

/-- **Weyl differencing.** `H^2 ‖∑_{x<n} z x‖^2 ≤ (n + (H-1) D) ‖∑_{h,h'<H} cor z n D h h'‖`. -/
theorem vdc_core (z : ℕ → ℂ) (n D H : ℕ) :
    (H : ℝ) ^ 2 * ‖∑ x ∈ range n, z x‖ ^ 2 ≤
      ((n + (H - 1) * D : ℕ) : ℝ) * ‖∑ h ∈ range H, ∑ h' ∈ range H, cor z n D h h'‖ := by
  classical
  set N := n + (H - 1) * D with hN
  let A : ℕ → ℕ → ℕ → ℂ := fun u h x => if x + h * D = u then z x else 0
  let Y : ℕ → ℂ := fun u => ∑ h ∈ range H, ∑ x ∈ range n, A u h x
  have hmem : ∀ h ∈ range H, ∀ x ∈ range n, x + h * D ∈ range N := by
    intro h hh x hx
    simp only [mem_range] at hh hx ⊢
    have : h * D ≤ (H - 1) * D := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the sum of the `Y u` is `H S`
  have h1 : ∑ u ∈ range N, Y u = H * ∑ x ∈ range n, z x := by
    simp only [Y, A]
    rw [sum_comm]
    have : ∀ h ∈ range H, ∑ u ∈ range N, ∑ x ∈ range n, (if x + h * D = u then z x else 0) =
        ∑ x ∈ range n, z x := by
      intro h hh
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_ite_eq, ite_eq_left (hmem h hh x hx)]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  -- the sum of the `‖Y u‖^2` is the sum of the correlations
  have hpt : ∀ h ∈ range H, ∀ x ∈ range n, ∀ h' x', ∑ u ∈ range N, A u h x * conj (A u h' x') =
      if x + h * D = x' + h' * D then z x * conj (z x') else 0 := by
    intro h hh x hx h' x'
    simp only [A, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (hmem h hh x hx)]
    by_cases hc : x + h * D = x' + h' * D
    · rw [ite_eq_left hc, ite_eq_left hc.symm]
    · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc), map_zero, mul_zero]
  have h2 : ∑ u ∈ range N, ((‖Y u‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ range H, ∑ h' ∈ range H, cor z n D h h' := by
    have e1 : ∀ u, ((‖Y u‖ ^ 2 : ℝ) : ℂ) = ∑ h' ∈ range H, ∑ x' ∈ range n, ∑ h ∈ range H,
        ∑ x ∈ range n, A u h x * conj (A u h' x') := by
      intro u
      push_cast
      rw [← Complex.mul_conj']
      simp only [Y, map_sum, sum_mul, mul_sum]
    simp only [e1]
    calc ∑ u ∈ range N, ∑ h' ∈ range H, ∑ x' ∈ range n, ∑ h ∈ range H, ∑ x ∈ range n,
          A u h x * conj (A u h' x')
        = ∑ h' ∈ range H, ∑ x' ∈ range n, ∑ h ∈ range H, ∑ x ∈ range n,
          ∑ u ∈ range N, A u h x * conj (A u h' x') := by
          rw [sum_comm]
          refine sum_congr rfl fun h' _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun x' _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_comm]
      _ = ∑ h' ∈ range H, ∑ x' ∈ range n, ∑ h ∈ range H, ∑ x ∈ range n,
          if x + h * D = x' + h' * D then z x * conj (z x') else 0 :=
          sum_congr rfl fun h' _ => sum_congr rfl fun x' _ => sum_congr rfl fun h hh =>
            sum_congr rfl fun x hx => hpt h hh x hx h' x'
      _ = ∑ h' ∈ range H, ∑ h ∈ range H, ∑ x' ∈ range n, ∑ x ∈ range n,
          if x + h * D = x' + h' * D then z x * conj (z x') else 0 :=
          sum_congr rfl fun h' _ => sum_comm
      _ = ∑ h ∈ range H, ∑ h' ∈ range H, ∑ x' ∈ range n, ∑ x ∈ range n,
          if x + h * D = x' + h' * D then z x * conj (z x') else 0 := sum_comm
      _ = ∑ h ∈ range H, ∑ h' ∈ range H, cor z n D h h' :=
          sum_congr rfl fun h _ => sum_congr rfl fun h' _ => sum_comm
  have h3 : ∑ u ∈ range N, ‖Y u‖ ^ 2 = ‖∑ h ∈ range H, ∑ h' ∈ range H, cor z n D h h'‖ := by
    rw [← h2, ← Complex.ofReal_sum, Complex.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  -- Cauchy–Schwarz
  have h4 : ‖∑ u ∈ range N, Y u‖ ^ 2 ≤ (N : ℝ) * ∑ u ∈ range N, ‖Y u‖ ^ 2 := by
    calc ‖∑ u ∈ range N, Y u‖ ^ 2 ≤ (∑ u ∈ range N, ‖Y u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (#(range N) : ℝ) * ∑ u ∈ range N, ‖Y u‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (N : ℝ) * ∑ u ∈ range N, ‖Y u‖ ^ 2 := by rw [card_range]
  calc (H : ℝ) ^ 2 * ‖∑ x ∈ range n, z x‖ ^ 2 = ‖∑ u ∈ range N, Y u‖ ^ 2 := by
        rw [h1, norm_mul, Complex.norm_natCast, mul_pow]
    _ ≤ (N : ℝ) * ∑ u ∈ range N, ‖Y u‖ ^ 2 := h4
    _ = _ := by rw [h3]

theorem cor_self (z : ℕ → ℂ) (n D h : ℕ) : cor z n D h h = ∑ x ∈ range n, z x * conj (z x) := by
  unfold cor
  refine sum_congr rfl fun x hx => ?_
  simp only [add_left_inj]
  rw [sum_ite_eq, ite_eq_left hx]

theorem norm_cor_self_le {z : ℕ → ℂ} (hz : ∀ x, ‖z x‖ = 1) (n D h : ℕ) :
    ‖cor z n D h h‖ ≤ n := by
  rw [cor_self]
  calc _ ≤ ∑ x ∈ range n, ‖z x * conj (z x)‖ := norm_sum_le _ _
    _ = n := by simp [hz]

theorem cor_swap (z : ℕ → ℂ) (n D h h' : ℕ) : cor z n D h' h = conj (cor z n D h h') := by
  unfold cor
  rw [map_sum, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun x' _ => ?_
  by_cases hc : x + h * D = x' + h' * D
  · rw [ite_eq_left hc.symm, ite_eq_left hc, map_mul, Complex.conj_conj, mul_comm]
  · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc, map_zero]

/-- For `h < h'` the correlation is a window sum of the products `z (x + dD) conj (z x)`,
`d = h' - h`. -/
theorem cor_lt (z : ℕ → ℂ) (n D : ℕ) {h h' : ℕ} (hlt : h < h') :
    cor z n D h h' =
      ∑ x' ∈ range (n - (h' - h) * D), z (x' + (h' - h) * D) * conj (z x') := by
  classical
  unfold cor
  rw [sum_comm]
  have hiff : ∀ x x' : ℕ, x + h * D = x' + h' * D ↔ x = x' + (h' - h) * D := by
    intro x x'
    have : h' * D = h * D + (h' - h) * D := by
      rw [← add_mul, Nat.add_sub_cancel' hlt.le]
    omega
  have : ∀ x' ∈ range n, (∑ x ∈ range n,
      if x + h * D = x' + h' * D then z x * conj (z x') else 0) =
      if x' + (h' - h) * D ∈ range n then z (x' + (h' - h) * D) * conj (z x') else 0 := by
    intro x' _
    rw [← sum_ite_eq' (range n) (x' + (h' - h) * D) (fun x => z x * conj (z x'))]
    exact sum_congr rfl fun x _ => if_congr (hiff x x') rfl rfl
  rw [sum_congr rfl this, ← sum_filter]
  congr 1
  ext x'
  simp only [mem_filter, mem_range]
  omega

/-! ## The van der Corput step -/

/-- The phase of a correlation term. -/
theorem e3_mul_conj_shift {t e : ℕ} (he : e ≤ t) {a w : ℤ} {m : ℕ}
    (hw : (2 : ℤ) ^ m - 1 = 3 ^ e * w) (x : ℕ) :
    e3 t (a * 2 ^ (x + m)) * conj (e3 t (a * 2 ^ x)) = e3 (t - e) (a * w * 2 ^ x) := by
  rw [← e3_neg, ← e3_add]
  rw [show a * 2 ^ (x + m) + -(a * 2 ^ x) = 3 ^ e * (a * w * 2 ^ x) by
    rw [pow_add]; linear_combination (a * 2 ^ x) * hw]
  exact e3_pow_mul (by omega) _

/-- `2^(dD) - 1 = 3^e w` with `3 ∤ w` and `k + 1 ≤ e ≤ t - 2`, for `D = 2·3^k`, `1 ≤ d < 3^j`,
`j + k + 2 ≤ t`. -/
theorem two_pow_sub_one_factor {t k j d : ℕ} (hj : j + k + 2 ≤ t) (hd0 : 1 ≤ d) (hd : d < 3 ^ j) :
    ∃ e : ℕ, ∃ w : ℤ, ¬ (3 : ℤ) ∣ w ∧ k + 1 ≤ e ∧ e + 2 ≤ t ∧
      (2 : ℤ) ^ (d * (2 * 3 ^ k)) - 1 = 3 ^ e * w := by
  set m := d * (2 * 3 ^ k) with hm
  have hm0 : 0 < m := by positivity
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hne : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm0
    omega
  obtain ⟨e, w, hw3, hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne 3 (by norm_num)
  have hcast : (2 : ℤ) ^ m - 1 = 3 ^ e * (w : ℤ) := by
    have : ((2 ^ m - 1 : ℕ) : ℤ) = ((3 ^ e * w : ℕ) : ℤ) := by rw [hw]
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hw3' : ¬ (3 : ℤ) ∣ (w : ℤ) := fun h => hw3 (by exact_mod_cast h)
  refine ⟨e, w, hw3', ?_, ?_, hcast⟩
  · -- `3^(k+1) ∣ 2^(2·3^k) - 1 ∣ 2^m - 1`
    by_contra hlt
    have hdvd : (3 : ℤ) ^ (k + 1) ∣ 2 ^ m - 1 := by
      refine (three_pow_dvd_two_pow_sub_one k).trans ?_
      rw [show m = 2 * 3 ^ k * d by rw [hm]; ring, pow_mul (2 : ℤ) (2 * 3 ^ k) d]
      exact sub_one_dvd_pow_sub_one ((2 : ℤ) ^ (2 * 3 ^ k)) d
    rw [hcast] at hdvd
    have h2 : (3 : ℤ) ^ e * 3 ∣ 3 ^ e * w := by
      rw [← pow_succ]
      exact (pow_dvd_pow 3 (by omega)).trans hdvd
    exact hw3' ((mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 h2)
  · -- `2^m ≠ 1` mod `3^(t-1)` since `0 < m < 2·3^(t-2)`
    by_contra hlt
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    have hdvd : (3 : ℤ) ^ (n + 1) ∣ 2 ^ m - 1 := by
      rw [hcast]
      exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _
    have h0 : ((2 ^ m - 1 : ℤ) : ZMod (3 ^ (n + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast hdvd)
    push_cast at h0
    have hlt' : m < 2 * 3 ^ n := by
      have h3 : 3 ^ j * 3 ^ k ≤ 3 ^ n := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : d * 3 ^ k < 3 ^ j * 3 ^ k := Nat.mul_lt_mul_of_pos_right hd (by positivity)
      calc m = 2 * (d * 3 ^ k) := by rw [hm]; ring
        _ < 2 * (3 ^ j * 3 ^ k) := by omega
        _ ≤ 2 * 3 ^ n := by omega
    exact two_pow_ne_one hm0 hlt' (sub_eq_zero.1 h0)

/-- **Lemma C (3-adic van der Corput).** With `D = 2·3^k`, `H = 3^j`, `j + k + 2 ≤ t` and
`2·3^(j+k) ≤ L`: if every conductor `2 ≤ t' ≤ t - k - 1` satisfies `WinLe t' L B'`, then
`WinLe t L B` for every `B ≥ 0` with `2 L (L + 3^j B') ≤ 3^j B^2`. -/
theorem lemmaC {t k j L : ℕ} {B' B : ℝ} (hj : j + k + 2 ≤ t) (hD : 2 * 3 ^ (j + k) ≤ L)
    (hB'0 : 0 ≤ B') (hB0 : 0 ≤ B) (hB : 2 * (L : ℝ) * (L + 3 ^ j * B') ≤ 3 ^ j * B ^ 2)
    (hin : ∀ t', 2 ≤ t' → t' ≤ t - k - 1 → WinLe t' L B') : WinLe t L B := by
  intro a ha x₀ n hn
  rw [sum_Ico_e3_eq_range]
  set a' := a * 2 ^ x₀ with ha'
  have ha'3 : ¬ (3 : ℤ) ∣ a' := not_three_dvd_mul_two_pow ha x₀
  set z : ℕ → ℂ := fun x => e3 t (a' * 2 ^ x) with hz
  have hz1 : ∀ x, ‖z x‖ = 1 := fun x => norm_e3 _ _
  set D := 2 * 3 ^ k with hDdef
  set H := 3 ^ j with hHdef
  have hH0 : 0 < H := by positivity
  have hHD : H * D ≤ L := by
    calc H * D = 2 * 3 ^ (j + k) := by rw [hHdef, hDdef, pow_add]; ring
      _ ≤ L := hD
  -- correlations of distinct shifts are bounded by `B'`
  have hlt : ∀ h h', h < h' → h' < H → ‖cor z n D h h'‖ ≤ B' := by
    intro h h' hhh' hh'
    rw [cor_lt z n D hhh']
    obtain ⟨e, w, hw3, hke, het, hw⟩ :=
      two_pow_sub_one_factor (d := h' - h) hj (by omega) (by omega)
    have hphase : ∀ x', z (x' + (h' - h) * D) * conj (z x') = e3 (t - e) (a' * w * 2 ^ x') :=
      fun x' => e3_mul_conj_shift (by omega) hw x'
    rw [sum_congr rfl fun x' _ => hphase x']
    have hunit : ¬ (3 : ℤ) ∣ a' * w := fun h3 => (Int.prime_three.dvd_or_dvd h3).elim ha'3 hw3
    have := hin (t - e) (by omega) (by omega) (a' * w) hunit 0 (n - (h' - h) * D) (by omega)
    rwa [zero_add, ← range_eq_Ico] at this
  have hcor : ∀ h ∈ range H, ∀ h' ∈ range H,
      ‖cor z n D h h'‖ ≤ (if h = h' then (n : ℝ) else 0) + B' := by
    intro h hh h' hh'
    rw [mem_range] at hh hh'
    rcases lt_trichotomy h h' with hc | rfl | hc
    · rw [ite_eq_right hc.ne]
      linarith [hlt h h' hc hh']
    · rw [ite_eq_left rfl]
      linarith [norm_cor_self_le hz1 n D h]
    · rw [ite_eq_right hc.ne', cor_swap, Complex.norm_conj]
      linarith [hlt h' h hc hh]
  have hsum : ‖∑ h ∈ range H, ∑ h' ∈ range H, cor z n D h h'‖ ≤
      H * (n : ℝ) + (H : ℝ) ^ 2 * B' := by
    calc _ ≤ ∑ h ∈ range H, ‖∑ h' ∈ range H, cor z n D h h'‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range H, ∑ h' ∈ range H, ‖cor z n D h h'‖ :=
          sum_le_sum fun h _ => norm_sum_le _ _
      _ ≤ ∑ h ∈ range H, ∑ h' ∈ range H, ((if h = h' then (n : ℝ) else 0) + B') :=
          sum_le_sum fun h hh => sum_le_sum fun h' hh' => hcor h hh h' hh'
      _ = H * (n : ℝ) + (H : ℝ) ^ 2 * B' := by
          simp only [sum_add_distrib, sum_ite_eq, mem_range, sum_const, card_range,
            nsmul_eq_mul]
          rw [sum_congr rfl fun h hh => ite_eq_left (mem_range.1 hh), sum_const, card_range,
            nsmul_eq_mul]
          ring
  have hcore := vdc_core z n D H
  have hN : ((n + (H - 1) * D : ℕ) : ℝ) ≤ 2 * L := by
    have : (H - 1) * D ≤ H * D := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact_mod_cast (by omega : n + (H - 1) * D ≤ 2 * L)
  have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH0
  set S := ‖∑ x ∈ range n, z x‖ with hS
  have hmain : (H : ℝ) ^ 2 * S ^ 2 ≤ (H : ℝ) * (H * B ^ 2) := by
    calc (H : ℝ) ^ 2 * S ^ 2 ≤ ((n + (H - 1) * D : ℕ) : ℝ) * (H * (n : ℝ) + (H : ℝ) ^ 2 * B') :=
          hcore.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
      _ ≤ 2 * L * (H * (L : ℝ) + (H : ℝ) ^ 2 * B') := by
          apply mul_le_mul hN _ (by positivity) (by positivity)
          nlinarith
      _ = (H : ℝ) * (2 * L * (L + H * B')) := by ring
      _ ≤ (H : ℝ) * (H * B ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hHr.le
          have : ((H : ℕ) : ℝ) = (3 : ℝ) ^ j := by rw [hHdef]; push_cast; rfl
          rw [this]
          exact hB
  have hSB : S ^ 2 ≤ B ^ 2 := by
    have h2 : (H : ℝ) ^ 2 * S ^ 2 ≤ (H : ℝ) ^ 2 * B ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 hSB

end CollatzPosDens.Level.DesignP
