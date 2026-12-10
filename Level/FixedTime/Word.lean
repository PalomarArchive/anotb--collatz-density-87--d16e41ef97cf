module

public import Level.Defs
public import CollatzPosDens.Seed.S05PrefixResidue
public import CollatzPosDens.Maps.Syracuse
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Fixed binary time: binary words

Binary words `v ∈ {0,1}^*` (`List Bool`, head = first backward step), read backward from a
target `n`:
* `false` (a `0`): `x_i = 2 x_{i-1}`;
* `true` (a `1`): `x_i = (2 x_{i-1} - 1) / 3`.

* `ones v = d(v)`, `bwt v = 3^d / 2^|v|`, `boff v = ∑_{v_i = 1} 3^{c_{i-1}} 2^{-i}`,
  `bsrc v n = x_|v|`, and the affine identity `n = bwt v · bsrc v n + boff v`.
* `BValid n v`: the source is an integer (equivalently `n ≡ boff v (mod 3^d)`); for a positive
  integer `n` this forces every intermediate value to be a positive integer with
  `tmap x_i = x_{i-1}` (`tmap` = the shortcut map `T`).
* `Yv v = |v| - d(v) log₂ 3` (so `bwt v = 2^{-Yv v}`).
* `bgeom v`: the Lau (geometric) word of the gaps between ones (trailing zeros dropped), used to
  reach the upstream Lemma 6.5 table (`jointLaw`); `bexp`: the inverse expansion.
* The clocks along a valid word (`tmap`, `collatz` and `collatzAccel` iterates) and source
  distinctness (same length: injective; different lengths: `t` periodic).
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- `log₂ 3`. -/
noncomputable def L3 : ℝ := Real.logb 2 3

/-- `μ = 1 - (log₂ 3)/2 = 0.2075…`. -/
noncomputable def mu : ℝ := 1 - L3 / 2

/-- Binary words; the list head is the first backward step. -/
abbrev BWord := List Bool

/-- The odd count `d(v)`. -/
def ones (v : BWord) : ℕ := v.count true

/-- The weight `3^{d(v)} / 2^{|v|}`. -/
def bwt (v : BWord) : ℚ := 3 ^ ones v / 2 ^ v.length

/-- The offset `off(v) = ∑_{v_i = 1} 3^{c_{i-1}} 2^{-i}`. -/
def boff : BWord → ℚ
  | [] => 0
  | b :: v => (if b then 1 / 2 else 0) + (if b then 3 / 2 else 1 / 2) * boff v

/-- One backward step. -/
def bstep (b : Bool) (x : ℚ) : ℚ := if b then (2 * x - 1) / 3 else 2 * x

/-- The source `x_|v|` of `v` read backward from `n`. -/
def bsrc (v : BWord) (n : ℚ) : ℚ := v.foldl (fun x b => bstep b x) n

/-- `v` is valid at `n`: its source is an integer. -/
def BValid (n : ℚ) (v : BWord) : Prop := (bsrc v n).den = 1

instance (n : ℚ) (v : BWord) : Decidable (BValid n v) :=
  inferInstanceAs (Decidable ((bsrc v n).den = 1))

/-- The walk `Y(v) = |v| - d(v) log₂ 3`. -/
noncomputable def Yv (v : BWord) : ℝ := v.length - ones v * L3

/-- The shortcut map `T(n) = n/2` (even), `(3n+1)/2` (odd). -/
def tmap (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `t` is `T`-periodic. -/
def TPeriodic (t : ℕ) : Prop := ∃ a, 1 ≤ a ∧ tmap^[a] t = t

/-- The geometric word of the gaps between ones (auxiliary: `c` zeros already read). -/
def bgeomAux : ℕ → BWord → Word
  | _, [] => []
  | c, false :: v => bgeomAux (c + 1) v
  | c, true :: v => ⟨c + 1, Nat.succ_pos c⟩ :: bgeomAux 0 v

/-- The geometric (Lau) word of `v`: gaps between ones, trailing zeros dropped. -/
def bgeom (v : BWord) : Word := bgeomAux 0 v

/-- The binary expansion of a geometric word: letter `a` becomes `0^{a-1} 1`. -/
def bexp : Word → BWord
  | [] => []
  | a :: w => List.replicate ((a : ℕ) - 1) false ++ true :: bexp w

/-! ## Algebra of words -/

@[simp] theorem ones_nil : ones [] = 0 := rfl

@[simp] theorem ones_append (u v : BWord) : ones (u ++ v) = ones u + ones v := by
  simp [ones, List.count_append]

theorem ones_le_length (v : BWord) : ones v ≤ v.length := List.count_le_length

theorem bwt_append (u v : BWord) : bwt (u ++ v) = bwt u * bwt v := by
  simp only [bwt, ones_append, List.length_append, pow_add]
  field_simp

theorem bwt_pos (v : BWord) : 0 < bwt v := by
  unfold bwt; positivity

@[simp] theorem bwt_nil : bwt [] = 1 := by simp [bwt]

theorem bwt_cons (b : Bool) (v : BWord) :
    bwt (b :: v) = (if b then 3 / 2 else 1 / 2) * bwt v := by
  have h := bwt_append [b] v
  simp only [List.singleton_append] at h
  rw [h]
  cases b <;> norm_num [bwt, ones]

theorem boff_append (u v : BWord) : boff (u ++ v) = boff u + bwt u * boff v := by
  induction u with
  | nil => simp [boff]
  | cons b u ih =>
    rw [List.cons_append, bwt_cons]
    simp only [boff, ih]
    ring

theorem bsrc_append (u v : BWord) (n : ℚ) : bsrc (u ++ v) n = bsrc v (bsrc u n) := by
  simp [bsrc, List.foldl_append]

/-- **Affine identity** `n = bwt v · bsrc v n + boff v` (Lau (3.1) at fixed time). -/
theorem affine_identity (v : BWord) (n : ℚ) : n = bwt v * bsrc v n + boff v := by
  induction v generalizing n with
  | nil => simp [bsrc, boff]
  | cons b v ih =>
    have h1 : bsrc (b :: v) n = bsrc v (bstep b n) := rfl
    have h2 := ih (bstep b n)
    rw [h1, bwt_cons]
    simp only [boff]
    cases b
    · simp only [bstep, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      linear_combination (1 / 2 : ℚ) * h2
    · simp only [bstep, ↓reduceIte] at h2 ⊢
      linear_combination (3 / 2 : ℚ) * h2

theorem boff_nonneg (v : BWord) : 0 ≤ boff v := by
  induction v with
  | nil => simp [boff]
  | cons b v ih =>
    simp only [boff]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- `off(v) ≤ (3/2)^|v| - 1 < (3/2)^|v|`. -/
theorem boff_le (v : BWord) : boff v ≤ (3 / 2) ^ v.length - 1 := by
  induction v with
  | nil => simp [boff]
  | cons b v ih =>
    have h1 : (1 : ℚ) ≤ (3 / 2) ^ v.length := one_le_pow₀ (by norm_num)
    have h0 := boff_nonneg v
    simp only [boff, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem two_rpow_Yv (v : BWord) : (2 : ℝ) ^ Yv v = 2 ^ v.length / 3 ^ ones v := by
  have h3 : (2 : ℝ) ^ ((ones v : ℝ) * L3) = 3 ^ ones v := by
    rw [mul_comm, Real.rpow_mul (by norm_num), L3,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  rw [Yv, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, h3]

/-- The offset of a word equals that of its geometric word. -/
theorem bgeomAux_false (c : ℕ) (v : BWord) : bgeomAux c (false :: v) = bgeomAux (c + 1) v := rfl

theorem bgeomAux_true (c : ℕ) (v : BWord) :
    bgeomAux c (true :: v) = c.succPNat :: bgeomAux 0 v := rfl

theorem off_bgeomAux (c : ℕ) (v : BWord) : off (bgeomAux c v) = (1 / 2) ^ c * boff v := by
  induction v generalizing c with
  | nil => simp [bgeomAux, boff]
  | cons b v ih =>
    cases b
    · rw [bgeomAux_false, ih]
      simp only [boff, Bool.false_eq_true, ↓reduceIte, pow_succ]
      ring
    · rw [bgeomAux_true, off_cons, ih, Nat.succPNat_coe]
      simp only [boff, ↓reduceIte, pow_zero, one_mul]
      rw [one_div_pow, pow_succ]
      field_simp

theorem boff_eq_off_bgeom (v : BWord) : boff v = off (bgeom v) := by
  rw [bgeom, off_bgeomAux]
  simp

theorem length_bgeomAux (c : ℕ) (v : BWord) : (bgeomAux c v).length = ones v := by
  induction v generalizing c with
  | nil => simp [bgeomAux]
  | cons b v ih =>
    cases b
    · rw [bgeomAux_false, ih]
      simp [ones]
    · rw [bgeomAux_true, List.length_cons, ih]
      simp [ones]

theorem length_bgeom (v : BWord) : (bgeom v).length = ones v := length_bgeomAux 0 v

/-! ## Validity and the forward orbit -/

theorem bvalid_iff_exists_int {n : ℚ} {v : BWord} : BValid n v ↔ ∃ s : ℤ, bsrc v n = s := by
  unfold BValid
  constructor
  · intro h
    exact ⟨(bsrc v n).num, ((Rat.den_eq_one_iff _).1 h).symm⟩
  · rintro ⟨s, hs⟩
    rw [hs]
    simp

/-- `ℤ[1/3] ∩ ℤ[1/2] = ℤ`. -/
theorem exists_int_of_mul_pow {x : ℚ} {a b : ℕ} {p r : ℤ} (hp : x * 3 ^ a = p)
    (hr : x * 2 ^ b = r) : ∃ s : ℤ, x = s := by
  have hcop : IsCoprime ((3 : ℤ) ^ a) (2 ^ b) := by
    apply IsCoprime.pow
    exact ⟨1, -1, by norm_num⟩
  have hpr : p * 2 ^ b = r * 3 ^ a := by
    have : (p : ℚ) * 2 ^ b = (r : ℚ) * 3 ^ a := by rw [← hp, ← hr]; ring
    exact_mod_cast this
  have hdvd : (3 : ℤ) ^ a ∣ p * 2 ^ b := ⟨r, by rw [hpr]; ring⟩
  obtain ⟨s, hs⟩ := hcop.dvd_of_dvd_mul_right hdvd
  refine ⟨s, ?_⟩
  have h3 : (3 : ℚ) ^ a ≠ 0 := by positivity
  have : x * 3 ^ a = (s : ℚ) * 3 ^ a := by rw [hp, hs]; push_cast; ring
  exact mul_right_cancel₀ h3 this

theorem bwt_mul_two_pow (v : BWord) : bwt v * 2 ^ v.length = 3 ^ ones v := by
  unfold bwt
  field_simp

/-- `2^|v| off(v)` is an integer. -/
theorem boff_mul_two_pow (v : BWord) : ∃ m : ℤ, boff v * 2 ^ v.length = m := by
  induction v with
  | nil => exact ⟨0, by simp [boff]⟩
  | cons b v ih =>
    obtain ⟨m, hm⟩ := ih
    cases b
    · refine ⟨m, ?_⟩
      simp only [boff, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      rw [← hm]
      ring
    · refine ⟨2 ^ v.length + 3 * m, ?_⟩
      simp only [boff, ↓reduceIte, List.length_cons, pow_succ]
      push_cast
      rw [← hm]
      ring

/-- Validity of a concatenation, at an integer target (intermediate integrality:
`ℤ[1/2] ∩ ℤ[1/3] = ℤ`). -/
theorem bvalid_append_iff {n : ℤ} {u v : BWord} :
    BValid n (u ++ v) ↔ BValid n u ∧ BValid (bsrc u n) v := by
  simp only [bvalid_iff_exists_int, bsrc_append]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨?_, y, hy⟩
    obtain ⟨mu', hmu⟩ := boff_mul_two_pow u
    obtain ⟨mv, hmv⟩ := boff_mul_two_pow v
    have hu := affine_identity u n
    have hv := affine_identity v (bsrc u n)
    rw [hy] at hv
    refine exists_int_of_mul_pow (a := ones u) (b := v.length)
      (p := 2 ^ u.length * n - mu') (r := 3 ^ ones v * y + mv) ?_ ?_
    · push_cast
      rw [← hmu, ← bwt_mul_two_pow u]
      linear_combination (-(2 : ℚ) ^ u.length) * hu
    · push_cast
      rw [← hmv, ← bwt_mul_two_pow v]
      linear_combination ((2 : ℚ) ^ v.length) * hv
  · rintro ⟨-, h⟩
    exact h

/-- Valid sources from a positive integer target are positive (every intermediate value is a
positive integer, and `x ≥ 1` gives `(2x - 1)/3 > 0`). -/
theorem bsrc_pos_of_valid {n : ℤ} (hn : 0 < n) {v : BWord} (h : BValid (n : ℚ) v) :
    0 < bsrc v n := by
  induction v generalizing n with
  | nil => simpa [bsrc] using hn
  | cons b v ih =>
    rw [show b :: v = [b] ++ v from rfl, bvalid_append_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨m, hm⟩ := bvalid_iff_exists_int.1 h1
    rw [show b :: v = [b] ++ v from rfl, bsrc_append, hm]
    rw [hm] at h2
    refine ih ?_ h2
    have hb : bsrc [b] (n : ℚ) = bstep b n := rfl
    rw [hb] at hm
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have : (0 : ℚ) < m := by
      rw [← hm]
      cases b
      · simp only [bstep, Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [bstep, ↓reduceIte]
        exact div_pos (by linarith) (by norm_num)
    exact_mod_cast this

/-- One backward step from a positive integer `n` along a valid word: the next value is a
positive integer `k`, with `k = 2n` (a `0`) or `3k + 1 = 2n` (a `1`). -/
theorem bsrc_cons_nat {n s : ℕ} (hn : 1 ≤ n) {b : Bool} {v : BWord}
    (h : bsrc (b :: v) n = s) :
    ∃ k : ℕ, bsrc v k = s ∧ 1 ≤ k ∧ (b = false → k = 2 * n) ∧ (b = true → 3 * k + 1 = 2 * n) := by
  have hval : BValid (((n : ℤ)) : ℚ) ([b] ++ v) := by
    rw [bvalid_iff_exists_int]
    exact ⟨s, by simpa using h⟩
  obtain ⟨h1, -⟩ := bvalid_append_iff.1 hval
  obtain ⟨m, hm⟩ := bvalid_iff_exists_int.1 h1
  have hb : bsrc [b] (((n : ℤ)) : ℚ) = bstep b n := by simp [bsrc]
  rw [hb] at hm
  have hstep : bsrc v (bstep b n) = s := h
  have hmeq : (b = false → m = 2 * n) ∧ (b = true → 3 * m + 1 = 2 * n) := by
    cases b
    · simp only [bstep, Bool.false_eq_true, ↓reduceIte] at hm
      refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
      exact_mod_cast hm.symm
    · simp only [bstep, ↓reduceIte] at hm
      refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      have : (3 * m + 1 : ℚ) = 2 * n := by
        rw [← hm]
        ring
      exact_mod_cast this
  have hm0 : 0 ≤ m := by
    cases b
    · have := hmeq.1 rfl
      omega
    · have := hmeq.2 rfl
      omega
  refine ⟨m.toNat, ?_, ?_, fun hb => ?_, fun hb => ?_⟩
  · rw [← hstep, hm]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hm0)
  · cases b
    · have := hmeq.1 rfl
      omega
    · have := hmeq.2 rfl
      omega
  · have := hmeq.1 hb
    omega
  · have := hmeq.2 hb
    omega

theorem collatz_two_mul (y : ℕ) : collatz (2 * y) = y := by
  rw [collatz, if_pos (by omega)]
  omega

theorem tmap_two_mul (y : ℕ) : tmap (2 * y) = y := by
  rw [tmap, if_pos (by omega)]
  omega

theorem tmap_of_step {n k : ℕ} {b : Bool} (h0 : b = false → k = 2 * n)
    (h1 : b = true → 3 * k + 1 = 2 * n) : tmap k = n := by
  cases b
  · rw [h0 rfl, tmap_two_mul]
  · have := h1 rfl
    rw [tmap, if_neg (by omega)]
    omega

/-- The forward `T`-orbit of a valid source returns to the target in `|v|` steps. -/
theorem tmap_iterate_of_bsrc {n s : ℕ} (hn : 1 ≤ n) {v : BWord} (h : bsrc v n = s) :
    tmap^[v.length] s = n := by
  induction v generalizing n with
  | nil =>
    simp only [bsrc, List.foldl_nil, Nat.cast_inj] at h
    simp [h]
  | cons b v ih =>
    obtain ⟨k, hk, hk1, h0, h1⟩ := bsrc_cons_nat hn h
    rw [List.length_cons, Function.iterate_succ_apply', ih hk1 hk]
    exact tmap_of_step h0 h1

/-- A `T`-step at an odd value is two Collatz steps, at an even value one. -/
theorem collatz_iterate_of_bsrc {n s : ℕ} (hn : 1 ≤ n) {v : BWord} (h : bsrc v n = s) :
    collatz^[v.length + ones v] s = n := by
  induction v generalizing n with
  | nil =>
    simp only [bsrc, List.foldl_nil, Nat.cast_inj] at h
    simp [h]
  | cons b v ih =>
    obtain ⟨k, hk, hk1, h0, h1⟩ := bsrc_cons_nat hn h
    have ih' := ih hk1 hk
    cases b
    · rw [show (false :: v).length + ones (false :: v) = (v.length + ones v) + 1 by
          simp [ones]; ring,
        Function.iterate_succ_apply', ih', h0 rfl, collatz_two_mul]
    · have h1' := h1 rfl
      rw [show (true :: v).length + ones (true :: v) = (v.length + ones v) + 1 + 1 by
          simp [ones]; ring,
        Function.iterate_succ_apply', Function.iterate_succ_apply', ih']
      have hk3 : collatz k = 2 * n := by
        rw [collatz, if_neg (by omega)]
        omega
      rw [hk3, collatz_two_mul]

/-- A valid word ending in a `1` has an odd source. -/
theorem odd_of_bsrc {n s : ℕ} (hn : 1 ≤ n) {v : BWord} (hv : v.getLast? = some true)
    (h : bsrc v n = s) : Odd s := by
  induction v generalizing n with
  | nil => simp at hv
  | cons b v ih =>
    obtain ⟨k, hk, hk1, h0, h1⟩ := bsrc_cons_nat hn h
    cases v with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      simp only [bsrc, List.foldl_nil, Nat.cast_inj] at hk
      subst hk
      have := h1 rfl
      rw [Nat.odd_iff]
      omega
    | cons c v' =>
      rw [List.getLast?_cons_cons] at hv
      exact ih hk1 hv hk

/-- The odd part `n / 2^{v₂(n)}`. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

theorem oddPart_two_mul {n : ℕ} (hn : n ≠ 0) : oddPart (2 * n) = oddPart n := by
  unfold oddPart
  rw [padicValNat.mul (by norm_num) hn, padicValNat_self, pow_add, pow_one,
    Nat.mul_div_mul_left _ _ (by norm_num)]

theorem oddPart_of_odd {n : ℕ} (h : Odd n) : oddPart n = n := by
  unfold oddPart
  rw [padicValNat.eq_zero_of_not_dvd (by rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.1 h),
    pow_zero, Nat.div_one]

theorem collatzAccel_eq_oddPart (m : ℕ) : collatzAccel m = oddPart (3 * m + 1) := rfl

/-- Along a valid word ending in `1`, `d(v)` Syracuse steps reach the odd part of the target. -/
theorem collatzAccel_iterate_aux (v : BWord) {n s : ℕ} (hn : 1 ≤ n)
    (hv : v.getLast? = some true) (h : bsrc v n = s) : collatzAccel^[ones v] s = oddPart n := by
  induction v generalizing n with
  | nil => simp at hv
  | cons b v ih =>
    obtain ⟨k, hk, hk1, h0, h1⟩ := bsrc_cons_nat hn h
    cases b
    · cases v with
      | nil => simp at hv
      | cons c v' =>
        rw [List.getLast?_cons_cons] at hv
        rw [show ones (false :: c :: v') = ones (c :: v') by simp [ones], ih hk1 hv hk, h0 rfl,
          oddPart_two_mul (by omega)]
    · have h1' := h1 rfl
      cases v with
      | nil =>
        simp only [bsrc, List.foldl_nil, Nat.cast_inj] at hk
        subst hk
        rw [show ones [true] = 0 + 1 by simp [ones], Function.iterate_succ_apply',
          Function.iterate_zero_apply, collatzAccel_eq_oddPart, h1', oddPart_two_mul (by omega)]
      | cons c v' =>
        rw [List.getLast?_cons_cons] at hv
        have hko : Odd k := by rw [Nat.odd_iff]; omega
        rw [show ones (true :: c :: v') = ones (c :: v') + 1 by simp [ones],
          Function.iterate_succ_apply', ih hk1 hv hk, oddPart_of_odd hko, collatzAccel_eq_oddPart,
          h1', oddPart_two_mul (by omega)]

/-- From an odd target, a valid word ending in `1` takes `d(v)` Syracuse steps. -/
theorem collatzAccel_iterate_of_bsrc {n s : ℕ} (hn : Odd n) {v : BWord}
    (hv : v.getLast? = some true) (h : bsrc v n = s) : collatzAccel^[ones v] s = n := by
  have h := collatzAccel_iterate_aux v hn.pos hv h
  rwa [oddPart_of_odd hn] at h

/-- Same length and same source: same word (the length-`|v|` `T`-orbit is determined by its
start). -/
theorem eq_of_bsrc_eq {n s : ℕ} (hn : 1 ≤ n) {u v : BWord} (hl : u.length = v.length)
    (hu : bsrc u n = s) (hv : bsrc v n = s) : u = v := by
  induction u generalizing n v with
  | nil =>
    simp only [List.length_nil] at hl
    exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨k, hk, hk1, h0, h1⟩ := bsrc_cons_nat hn hu
      obtain ⟨k', hk', hk1', h0', h1'⟩ := bsrc_cons_nat hn hv
      have e1 := tmap_iterate_of_bsrc hk1 hk
      have e2 := tmap_iterate_of_bsrc hk1' hk'
      rw [hl] at e1
      have hkk : k = k' := e1.symm.trans e2
      subst hkk
      have hab : a = b := by
        cases a <;> cases b
        · rfl
        · have := h0 rfl; have := h1' rfl; omega
        · have := h1 rfl; have := h0' rfl; omega
        · rfl
      subst hab
      rw [ih hk1 hl hk hk']

/-- Different lengths and the same source force `t` to be `T`-periodic. -/
theorem tPeriodic_of_bsrc_eq {n s : ℕ} (hn : 1 ≤ n) {u v : BWord} (hl : u.length < v.length)
    (hu : bsrc u n = s) (hv : bsrc v n = s) : TPeriodic n := by
  refine ⟨v.length - u.length, by omega, ?_⟩
  have h1 := tmap_iterate_of_bsrc hn hu
  have h2 := tmap_iterate_of_bsrc hn hv
  conv_lhs => rw [← h1]
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hl.le, h2]

theorem tmap_iterate_two_pow_mul (k z : ℕ) : tmap^[k] (2 ^ k * z) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, tmap_two_mul, ih]

/-- An odd number reaches its Syracuse image along its `T`-orbit. -/
theorem exists_tmap_collatzAccel {x : ℕ} (hx : Odd x) : ∃ k, tmap^[k] x = collatzAccel x := by
  have h := two_pow_mul_collatzAccel x
  have hc := odd_collatzAccel x
  set c := collatzAccel x
  obtain ⟨w, hw⟩ : ∃ w, padicValNat 2 (3 * x + 1) = w + 1 := by
    rcases Nat.eq_zero_or_pos (padicValNat 2 (3 * x + 1)) with h0 | h0
    · rw [h0, pow_zero, one_mul] at h
      rw [Nat.odd_iff] at hc hx
      omega
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [hw, pow_succ] at h
  have h' : 2 * (2 ^ w * c) = 3 * x + 1 := by rw [← h]; ring
  refine ⟨w + 1, ?_⟩
  have htx : tmap x = 2 ^ w * c := by
    rw [tmap, if_neg (by rw [Nat.odd_iff] at hx; omega)]
    omega
  rw [Function.iterate_succ_apply, htx, tmap_iterate_two_pow_mul]

/-- The Syracuse orbit of an odd number lies on its `T`-orbit. -/
theorem exists_tmap_collatzAccel_iterate (r : ℕ) {x : ℕ} (hx : Odd x) :
    ∃ K, tmap^[K] x = collatzAccel^[r] x := by
  induction r generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    obtain ⟨k, hk⟩ := exists_tmap_collatzAccel hx
    obtain ⟨K, hK⟩ := ih (odd_collatzAccel x)
    refine ⟨K + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hK, Function.iterate_succ_apply]

theorem tmap_iterate_one (j : ℕ) : tmap^[j] 1 = 1 ∨ tmap^[j] 1 = 2 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> simp [tmap]

/-- An odd seed `t > 2` reaching `1` under Syracuse is not `T`-periodic (the `T`-orbit of `1` is
`{1, 2}`). -/
theorem not_tPeriodic_of_collatzAccel {t r : ℕ} (hodd : Odd t) (ht : 2 < t)
    (h : collatzAccel^[r] t = 1) : ¬ TPeriodic t := by
  rintro ⟨a, ha, hper⟩
  obtain ⟨K, hK⟩ := exists_tmap_collatzAccel_iterate r hodd
  rw [h] at hK
  have hm : ∀ m, tmap^[a * m] t = t := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  have hK' : K ≤ a * K := Nat.le_mul_of_pos_left K ha
  have := hm K
  rw [show a * K = (a * K - K) + K by omega, Function.iterate_add_apply, hK] at this
  rcases tmap_iterate_one (a * K - K) with h1 | h1 <;> omega

end CollatzPosDens.Level.FixedTime
