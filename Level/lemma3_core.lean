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
public import CollatzPosDens.Maps.WordDetermined
public import CollatzPosDens.Recipe.SeedMargin
public import CollatzPosDens.Seed.S05GoodResidue
public import Level.Defs

/-!
# Lemma 3, combinatorial core

For a nonempty `G ⊆ ℤ/3^q` and a degree window `[lo, hi]` with `4 · 3^(q+d) ≤ 2^lo`,
`m_F · 3^(q+d) ≤ (5/4) · (hi + 1 - lo) · #tStarOf q d lo hi G`.

Proof: put `X(t) = ∑_{w ∈ F, w admissible from t.val, src ∈ G mod 3^q} 2^-deg(w)`.
* (target averaging) for each `w` of length `d` and each `y`, some class `t` mod `3^(q+d)` has
  `w` admissible from `t.val` with source `≡ y mod 3^q`, and these classes are distinct for
  distinct `y`; hence `∑_t X(t) ≥ #G · m_F`;
* (distinct sources) for fixed `t`, a degree `l` and a residue `y`, the admissible words of
  length `d` and degree `l` from `t.val` have distinct integer sources in an interval of length
  `2^l / 3^d`, all `≡ y mod 3^q`, so their total weight is at most
  `3^-(q+d) + 2^-l ≤ (5/4) 3^-(q+d)`; hence `X(t) ≤ (5/4)(hi + 1 - lo) #G 3^-(q+d)`;
* `X` vanishes off `tStarOf`.

Also: `GoodSet` is nonempty, and no class `t` with `3 ∣ t.val` lies in `TStar`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level


/-! ## Integrality along inverse orbits from an integer -/

/-- `off(w) · 2^{A(w)}` is an integer. -/
theorem exists_off_mul_two_pow_eq_int (w : Word) :
    ∃ c : ℤ, off w * 2 ^ Word.valSum w = c := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨2 ^ Word.valSum w + 3 * c, ?_⟩
    rw [off_cons, Word.valSum_cons, pow_add]
    push_cast
    rw [← hc]
    field_simp

/-- The affine identity multiplied out: `2^{A(w)} R = 3^{|w|} src(w, R) + off(w) 2^{A(w)}`. -/
theorem two_pow_mul_eq (w : Word) (R : ℚ) :
    2 ^ Word.valSum w * R = 3 ^ w.length * src w R + off w * 2 ^ Word.valSum w := by
  have h := congrArg (fun x => (2 : ℚ) ^ Word.valSum w * x) (eq_weight_mul_src_add_off w R)
  rw [h, Word.weight]
  field_simp

/-- A rational `x` with `3^a x` and `2^b x` integers is an integer. -/
theorem exists_int_of_mul_pow {x : ℚ} {a b : ℕ} {m n : ℤ} (hm : 3 ^ a * x = m)
    (hn : 2 ^ b * x = n) : ∃ k : ℤ, x = k := by
  obtain ⟨α, β, h⟩ : IsCoprime ((3 : ℤ) ^ a) (2 ^ b) :=
    (Int.isCoprime_iff_gcd_eq_one.2 (by decide)).pow
  refine ⟨α * m + β * n, ?_⟩
  have h' : (α : ℚ) * 3 ^ a + β * 2 ^ b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -x * h'

/-- The source of an admissible word is an integer. -/
theorem exists_src_eq_int {R : ℚ} {w : Word} (h : Admissible R w) : ∃ s : ℤ, src w R = s :=
  ⟨_, (Rat.coe_int_num_of_den_eq_one h.den_src_eq_one).symm⟩

/-- From an integer `R`, a word is admissible as soon as its source is an integer (the terms
of the inverse orbit have denominators that are both powers of `3` and powers of `2`). -/
theorem admissible_of_src_eq_int {R : ℤ} {w : Word} {s : ℤ} (hs : src w (R : ℚ) = s) :
    Admissible (R : ℚ) w := by
  rw [admissible_iff_exists_int]
  intro i _
  obtain ⟨cv, hcv⟩ := exists_off_mul_two_pow_eq_int (w.drop i)
  obtain ⟨cu, hcu⟩ := exists_off_mul_two_pow_eq_int (w.take i)
  have hsv : src (w.drop i) (inverseOrbit w R i) = s := by
    rw [inverseOrbit, ← src_append, List.take_append_drop, hs]
  have hu := two_pow_mul_eq (w.take i) R
  have hv := two_pow_mul_eq (w.drop i) (inverseOrbit w R i)
  rw [hcu] at hu
  rw [hcv, hsv] at hv
  refine exists_int_of_mul_pow (a := (w.take i).length) (b := Word.valSum (w.drop i))
    (m := 2 ^ Word.valSum (w.take i) * R - cu) (n := 3 ^ (w.drop i).length * s + cv) ?_ ?_
  · have : inverseOrbit w R i = src (w.take i) R := rfl
    rw [this]
    push_cast
    linarith
  · rw [hv]
    push_cast
    ring

/-- The last term before the end of a nonempty admissible word from an integer is odd. -/
theorem odd_of_src_eq_int {R : ℤ} {v : Word} (hv : Admissible (R : ℚ) v) (hne : v ≠ [])
    {x : ℤ} (hx : src v (R : ℚ) = x) : Odd x := by
  rcases List.eq_nil_or_concat' v with h | ⟨v₀, b, rfl⟩
  · exact absurd h hne
  obtain ⟨y, hy⟩ := exists_src_eq_int (admissible_append.1 hv).1
  rw [src_concat, hy, invStep] at hx
  have h3 : ((3 * x : ℤ) : ℚ) = ((2 ^ (b : ℕ) * y - 1 : ℤ) : ℚ) := by
    push_cast
    rw [← hx]
    ring
  have h3' : 3 * x = 2 ^ (b : ℕ) * y - 1 := by exact_mod_cast h3
  have he : Even ((2 : ℤ) ^ (b : ℕ) * y) :=
    (Int.even_pow.2 ⟨even_two, b.ne_zero⟩).mul_right y
  have ho : Odd (3 * x) := by
    rw [h3']
    exact he.sub_odd odd_one
  exact (Int.odd_mul.1 ho).2

/-- **Words are determined by their length and source, from any integer.** Variant of
`CollatzPosDens.Admissible.eq_of_src_eq` without the oddness and positivity of `R`. -/
theorem eq_of_src_eq_of_int {R : ℤ} {u u' : Word} (hlen : u.length = u'.length)
    (hu : Admissible (R : ℚ) u) (hu' : Admissible (R : ℚ) u')
    (hsrc : src u (R : ℚ) = src u' (R : ℚ)) : u = u' := by
  induction u using List.reverseRecOn generalizing u' with
  | nil => simpa [eq_comm] using hlen
  | append_singleton v a ih =>
    induction u' using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton v' a' =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have hv := (admissible_append.1 hu).1
      have hv' := (admissible_append.1 hu').1
      obtain ⟨x, hx⟩ := exists_src_eq_int hv
      obtain ⟨x', hx'⟩ := exists_src_eq_int hv'
      have hsrc' := hsrc
      rw [src_concat, src_concat, hx, hx', invStep, invStep] at hsrc'
      have hq : ((2 ^ (a : ℕ) * x : ℤ) : ℚ) = ((2 ^ (a' : ℕ) * x' : ℤ) : ℚ) := by
        push_cast
        linarith
      have hz : 2 ^ (a : ℕ) * x = 2 ^ (a' : ℕ) * x' := by exact_mod_cast hq
      have key : (a : ℕ) = a' ∧ x = x' := by
        by_cases hv0 : v = []
        · subst hv0
          have hv0' : v' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
          subst hv0'
          simp only [src_nil, Int.cast_inj] at hx hx'
          subst hx hx'
          have hR : R ≠ 0 := by
            rintro rfl
            obtain ⟨s, hs⟩ := exists_src_eq_int hu
            simp only [List.nil_append, src_cons, src_nil, invStep, Int.cast_zero,
              mul_zero, zero_sub] at hs
            have : ((3 * s : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
              push_cast
              rw [← hs]
              ring
            have : 3 * s = -1 := by exact_mod_cast this
            omega
          have h2 : (2 : ℤ) ^ (a : ℕ) = 2 ^ (a' : ℕ) := mul_right_cancel₀ hR hz
          refine ⟨?_, rfl⟩
          have h2' : (2 : ℕ) ^ (a : ℕ) = 2 ^ (a' : ℕ) := by exact_mod_cast h2
          exact Nat.pow_right_injective le_rfl h2'
        · have hv0' : v' ≠ [] := by
            intro h
            subst h
            exact hv0 (List.eq_nil_of_length_eq_zero (by simpa using hlen))
          exact eq_and_eq_of_two_pow_mul_eq (odd_of_src_eq_int hv hv0 hx)
            (odd_of_src_eq_int hv' hv0' hx') hz
      obtain ⟨haa, hxx⟩ := key
      rw [ih hlen hv hv' (by rw [hx, hx', hxx]), PNat.coe_inj.mp haa]

/-! ## Target averaging -/

/-- For a word `w` of length `d` and a residue `y` mod `3^q`, some class `t` mod `3^(q+d)` has
`w` admissible from `t.val` with source `≡ y` mod `3^q`. -/
theorem exists_admissible_src_cast_eq {q d : ℕ} {w : Word} (hw : w.length = d)
    (y : ResidueGroup q) :
    ∃ t : ResidueGroup (q + d), Admissible (t.val : ℚ) w ∧
      ((src w (t.val : ℚ)).num : ResidueGroup q) = y := by
  obtain ⟨c, hc⟩ := exists_off_mul_two_pow_eq_int w
  have hcop : Nat.Coprime 2 (3 ^ (q + d)) := Nat.Coprime.pow_right _ (by decide)
  set u : (ZMod (3 ^ (q + d)))ˣ := (ZMod.unitOfCoprime 2 hcop) ^ Word.valSum w with hu
  have hu2 : ((u : ZMod (3 ^ (q + d)))) = 2 ^ Word.valSum w := by
    simp [hu]
  set t : ZMod (3 ^ (q + d)) :=
    ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d))) *
      (3 ^ d * ((y.val : ℤ) : ZMod (3 ^ (q + d))) + (c : ZMod (3 ^ (q + d)))) with ht
  refine ⟨t, ?_⟩
  have ht2 : (2 : ZMod (3 ^ (q + d))) ^ Word.valSum w * t =
      3 ^ d * ((y.val : ℤ) : ZMod (3 ^ (q + d))) + (c : ZMod (3 ^ (q + d))) := by
    rw [← hu2, ht, Units.mul_inv_cancel_left]
  have hdvd : ((3 ^ (q + d) : ℕ) : ℤ) ∣
      2 ^ Word.valSum w * (t.val : ℤ) - (3 ^ d * (y.val : ℤ) + c) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ht2]
    simp
  obtain ⟨k, hk⟩ := hdvd
  set s : ℤ := y.val + 3 ^ q * k with hs
  have hsrc : src w ((t.val : ℤ) : ℚ) = s := by
    have h := two_pow_mul_eq w ((t.val : ℤ) : ℚ)
    rw [hw, hc] at h
    have hk' : ((2 ^ Word.valSum w * (t.val : ℤ) : ℤ) : ℚ) = ((3 ^ d * s + c : ℤ) : ℚ) := by
      congr 1
      rw [hs]
      push_cast at hk
      linear_combination hk
    push_cast at hk'
    have h3 : (3 : ℚ) ^ d * src w ((t.val : ℤ) : ℚ) = 3 ^ d * s := by
      push_cast at h ⊢
      linarith
    exact mul_left_cancel₀ (by positivity) h3
  have hcast : ((t.val : ℤ) : ℚ) = (t.val : ℚ) := Int.cast_natCast _
  refine ⟨hcast ▸ admissible_of_src_eq_int hsrc, ?_⟩
  rw [← hcast, hsrc, Rat.num_intCast, hs]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have : ((3 : ZMod (3 ^ q))) ^ q = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ q)
  rw [this]
  ring

/-- For a word of length `d`, at least `#G` classes `t` mod `3^(q+d)` have `w` admissible from
`t.val` with source in `G` mod `3^q`. -/
theorem card_le_card_filter_admissible {q d : ℕ} (G : Set (ResidueGroup q)) [DecidablePred (· ∈ G)]
    {w : Word} (hw : w.length = d)
    [DecidablePred fun t : ResidueGroup (q + d) =>
      Admissible (t.val : ℚ) w ∧ ((src w (t.val : ℚ)).num : ResidueGroup q) ∈ G] :
    #(univ.filter (· ∈ G)) ≤
      #(univ.filter fun t : ResidueGroup (q + d) =>
        Admissible (t.val : ℚ) w ∧ ((src w (t.val : ℚ)).num : ResidueGroup q) ∈ G) := by
  choose f hf using fun y : ResidueGroup q => exists_admissible_src_cast_eq (q := q) hw y
  refine card_le_card_of_injOn f ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨(hf y).1, by rw [(hf y).2]; exact hy⟩
  · intro y _ y' _ h
    have := (hf y).2
    rw [h, (hf y').2] at this
    exact this.symm

/-! ## Counting integers in a residue class -/

/-- An interval of length `L` contains at most `L / m + 1` integers in a residue class mod
`m`. -/
theorem card_le_div_add_one_of_dvd_sub {S : Finset ℤ} {m : ℕ} (hm : 0 < m) {r : ℤ} {A L : ℝ}
    (hL : 0 ≤ L) (hS : ∀ s ∈ S, A ≤ (s : ℝ) ∧ (s : ℝ) ≤ A + L ∧ (m : ℤ) ∣ s - r) :
    (#S : ℝ) ≤ L / m + 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  set a := ⌈(A - r) / m⌉
  set b := ⌊(A + L - r) / m⌋
  have hmaps : Set.MapsTo (fun s : ℤ => (s - r) / m) (S : Set ℤ) (Icc a b : Set ℤ) := by
    intro s hs
    obtain ⟨h1, h2, ⟨k, hk⟩⟩ := hS s hs
    have hk' : (s - r) / m = k := by rw [hk, Int.mul_ediv_cancel_left _ hmZ]
    have hsR : (s : ℝ) = r + m * k := by
      have : ((s - r : ℤ) : ℝ) = ((m * k : ℤ) : ℝ) := by rw [hk]
      push_cast at this
      linarith
    simp only [coe_Icc, Set.mem_Icc, hk']
    constructor
    · rw [Int.ceil_le, div_le_iff₀ hmR]
      linarith
    · rw [Int.le_floor, le_div_iff₀ hmR]
      linarith
  have hinj : Set.InjOn (fun s : ℤ => (s - r) / m) (S : Set ℤ) := by
    intro s hs s' hs' h
    obtain ⟨k, hk⟩ := (hS s hs).2.2
    obtain ⟨k', hk'⟩ := (hS s' hs').2.2
    simp only [hk, hk', Int.mul_ediv_cancel_left _ hmZ] at h
    rw [h] at hk
    linarith
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hc
  have h1 : (b : ℝ) ≤ (A + L - r) / m := Int.floor_le _
  have h2 : (A - r) / m ≤ (a : ℝ) := Int.le_ceil _
  have h3 : (A + L - r) / m - (A - r) / m = L / m := by
    field_simp
    ring
  rcases le_or_gt 0 (b + 1 - a) with h | h
  · have he : (((b + 1 - a).toNat : ℕ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    calc (#S : ℝ) ≤ (((b + 1 - a).toNat : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((b + 1 - a : ℤ) : ℝ) := he
      _ ≤ L / m + 1 := by push_cast; linarith
  · rw [Int.toNat_eq_zero.2 h.le] at hc
    have : #S = 0 := by omega
    rw [this, Nat.cast_zero]
    positivity

/-! ## The sup bound -/

/-- **Distinct sources.** Fix `R`, a degree `l` with `4 · 3^(q+d) ≤ 2^l` and a residue `y`.
The words of length `d`, degree `l` and offset `≤ 1`, admissible from `R` with source `≡ y`
mod `3^q`, have total weight `∑ 2^-l ≤ (5/4) 3^-(q+d)`. -/
theorem sum_inv_two_pow_le_of_fiber {q d l R : ℕ} (hl : 4 * 3 ^ (q + d) ≤ 2 ^ l)
    {y : ResidueGroup q} {S : Finset Word}
    (hS : ∀ w ∈ S, w.length = d ∧ Word.valSum w = l ∧ off w ≤ 1 ∧ Admissible (R : ℚ) w ∧
      ((src w (R : ℚ)).num : ResidueGroup q) = y) :
    ∑ w ∈ S, ((2 : ℝ) ^ Word.valSum w)⁻¹ ≤ (5 / 4) * ((3 : ℝ) ^ (q + d))⁻¹ := by
  have hcast : ((R : ℤ) : ℚ) = (R : ℚ) := Int.cast_natCast _
  have hsum : ∑ w ∈ S, ((2 : ℝ) ^ Word.valSum w)⁻¹ = #S * ((2 : ℝ) ^ l)⁻¹ := by
    rw [sum_congr rfl fun w hw => by rw [(hS w hw).2.1], sum_const, nsmul_eq_mul]
  rw [hsum]
  set φ : Word → ℤ := fun w => (src w (R : ℚ)).num
  have hφ : ∀ w ∈ S, src w (R : ℚ) = φ w := fun w hw =>
    (Rat.coe_int_num_of_den_eq_one (hS w hw).2.2.2.1.den_src_eq_one).symm
  have hinj : Set.InjOn φ (S : Set Word) := by
    intro w hw w' hw' h
    have hw1 := hS w hw
    have hw2 := hS w' hw'
    refine eq_of_src_eq_of_int (R := R) (by rw [hw1.1, hw2.1]) (hcast ▸ hw1.2.2.2.1)
      (hcast ▸ hw2.2.2.2.1) ?_
    rw [hcast, hφ w hw, hφ w' hw', h]
  have hcard : #(S.image φ) = #S := card_image_of_injOn hinj
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  have hcount : (#(S.image φ) : ℝ) ≤ (2 ^ l / 3 ^ d) / ((3 ^ q : ℕ) : ℝ) + 1 := by
    refine card_le_div_add_one_of_dvd_sub (by positivity) (r := (y.val : ℤ))
      (A := ((2 : ℝ) ^ l * R - 2 ^ l) / 3 ^ d) (by positivity) ?_
    intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hs
    obtain ⟨hlen, hval, hoff, -, hres⟩ := hS w hw
    have hid := two_pow_mul_eq w (R : ℚ)
    rw [hφ w hw, hlen, hval] at hid
    have hidR : (2 : ℝ) ^ l * R = 3 ^ d * (φ w : ℝ) + (off w : ℝ) * 2 ^ l := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hid
      push_cast at this
      exact this
    have hoffR : (off w : ℝ) ≤ 1 := by exact_mod_cast hoff
    have hoff0 : (0 : ℝ) ≤ off w := by exact_mod_cast off_nonneg w
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ h3]
      nlinarith
    · rw [← add_div, le_div_iff₀ h3]
      nlinarith
    · have : ((y.val : ℤ) : ResidueGroup q) = ((φ w : ℤ) : ResidueGroup q) := by
        rw [hres]
        simp
      exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
  rw [hcard] at hcount
  have hl' : (4 : ℝ) * 3 ^ (q + d) ≤ 2 ^ l := by exact_mod_cast hl
  have h3' : (0 : ℝ) < 3 ^ (q + d) := by positivity
  rw [mul_inv_le_iff₀ h2]
  calc (#S : ℝ) ≤ (2 ^ l / 3 ^ d) / ((3 ^ q : ℕ) : ℝ) + 1 := hcount
    _ = 2 ^ l / 3 ^ (q + d) + 1 := by
      push_cast
      rw [pow_add]
      field_simp
    _ ≤ 5 / 4 * ((3 : ℝ) ^ (q + d))⁻¹ * 2 ^ l := by
      rw [div_eq_mul_inv]
      have : 1 ≤ ((3 : ℝ) ^ (q + d))⁻¹ * 2 ^ l / 4 := by
        rw [le_div_iff₀ (by norm_num), one_mul, ← div_eq_inv_mul, le_div_iff₀ h3']
        linarith
      nlinarith

/-! ## Lemma 3 -/

/-- **Lemma 3, combinatorial core** (target averaging + distinct sources + `E X / sup X`).
For nonempty `G` and `4 · 3^(q+d) ≤ 2^lo`,
`m_F · 3^(q+d) ≤ (5/4) · (hi + 1 - lo) · #tStarOf q d lo hi G`. -/
theorem wordMassOf_mul_le_ncard_tStarOf {q d lo hi : ℕ} {G : Set (ResidueGroup q)}
    (hG : G.Nonempty) (hlo : 4 * 3 ^ (q + d) ≤ 2 ^ lo) :
    wordMassOf d lo hi * (3 : ℝ) ^ (q + d) ≤
      (5 / 4) * ((hi + 1 - lo : ℕ) : ℝ) * ((tStarOf q d lo hi G).ncard : ℝ) := by
  classical
  have hfin : {w : Word | IsWindowWord d lo hi w}.Finite :=
    (Word.finite_setOf_valSum_le hi).subset fun w hw => hw.2.2.1
  set F := hfin.toFinset with hF
  have hmemF : ∀ w, w ∈ F ↔ IsWindowWord d lo hi w := fun w => by simp [hF]
  have hmass : wordMassOf d lo hi = ∑ w ∈ F, ((2 : ℝ) ^ Word.valSum w)⁻¹ := by
    rw [wordMassOf, finsum_mem_eq_finite_toFinset_sum _ hfin]
  set Gs : Finset (ResidueGroup q) := univ.filter (· ∈ G) with hGs
  set cond : ResidueGroup (q + d) → Word → Prop := fun t w =>
    Admissible (t.val : ℚ) w ∧ ((src w (t.val : ℚ)).num : ResidueGroup q) ∈ G with hcond
  set f : Word → ℝ := fun w => ((2 : ℝ) ^ Word.valSum w)⁻¹ with hf
  set X : ResidueGroup (q + d) → ℝ := fun t => ∑ w ∈ F.filter (cond t), f w with hX
  set T : Finset (ResidueGroup (q + d)) := univ.filter (· ∈ tStarOf q d lo hi G) with hT
  set B : ℝ := ((hi + 1 - lo : ℕ) : ℝ) * #Gs * ((5 / 4) * ((3 : ℝ) ^ (q + d))⁻¹) with hB
  have hTn : (tStarOf q d lo hi G).ncard = #T := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext t
    simp [hT]
  -- lower bound on `∑ X`
  have hlow : (#Gs : ℝ) * wordMassOf d lo hi ≤ ∑ t, X t := by
    have hswap : ∑ t, X t = ∑ w ∈ F, (#(univ.filter fun t => cond t w) : ℝ) * f w := by
      simp only [hX, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hswap, hmass, mul_sum]
    refine sum_le_sum fun w hw => ?_
    have hw' := (hmemF w).1 hw
    have := card_le_card_filter_admissible (q := q) G hw'.1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  -- sup bound on `X`
  have hup : ∀ t, X t ≤ B := by
    intro t
    have hmaps : ∀ w ∈ F.filter (cond t),
        (Word.valSum w, ((src w (t.val : ℚ)).num : ResidueGroup q)) ∈ Icc lo hi ×ˢ Gs := by
      intro w hw
      obtain ⟨hwF, hc⟩ := mem_filter.1 hw
      have hw' := (hmemF w).1 hwF
      simp only [mem_product, mem_Icc, hGs, mem_filter, mem_univ, true_and]
      exact ⟨⟨hw'.2.1, hw'.2.2.1⟩, hc.2⟩
    simp only [hX]
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ p ∈ Icc lo hi ×ˢ Gs, ∑ w ∈ (F.filter (cond t)).filter
          (fun w => (Word.valSum w, ((src w (t.val : ℚ)).num : ResidueGroup q)) = p), f w
        ≤ ∑ p ∈ Icc lo hi ×ˢ Gs, (5 / 4) * ((3 : ℝ) ^ (q + d))⁻¹ := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpl, -⟩ := mem_product.1 hp
          have hl : 4 * 3 ^ (q + d) ≤ 2 ^ p.1 :=
            hlo.trans (Nat.pow_le_pow_right (by norm_num) (mem_Icc.1 hpl).1)
          refine sum_inv_two_pow_le_of_fiber (R := t.val) (y := p.2) hl ?_
          intro w hw
          obtain ⟨hw1, hwp⟩ := mem_filter.1 hw
          obtain ⟨hwF, hc⟩ := mem_filter.1 hw1
          have hw' := (hmemF w).1 hwF
          refine ⟨hw'.1, ?_, hw'.2.2.2, hc.1, ?_⟩
          · rw [← hwp]
          · rw [← hwp]
      _ = B := by
          rw [sum_const, nsmul_eq_mul, card_product, Nat.card_Icc, hB]
          push_cast
          ring
  have hzero : ∀ t ∉ T, X t = 0 := by
    intro t ht
    simp only [hX]
    rw [sum_eq_zero]
    intro w hw
    exfalso
    obtain ⟨hwF, hc⟩ := mem_filter.1 hw
    exact ht (mem_filter.2 ⟨mem_univ _, w, (hmemF w).1 hwF, hc⟩)
  have hsum : ∑ t, X t ≤ #T * B := by
    rw [← sum_subset (subset_univ T) (fun t _ ht => hzero t ht)]
    calc ∑ t ∈ T, X t ≤ ∑ _t ∈ T, B := sum_le_sum fun t _ => hup t
      _ = #T * B := by rw [sum_const, nsmul_eq_mul]
  have hGpos : (0 : ℝ) < #Gs := by
    obtain ⟨y, hy⟩ := hG
    exact_mod_cast card_pos.2 ⟨y, by simp [hGs, hy]⟩
  have h3 : (0 : ℝ) < 3 ^ (q + d) := by positivity
  rw [hTn]
  have key : (#Gs : ℝ) * (wordMassOf d lo hi * 3 ^ (q + d)) ≤
      (#Gs : ℝ) * ((5 / 4) * ((hi + 1 - lo : ℕ) : ℝ) * (#T : ℝ)) := by
    calc (#Gs : ℝ) * (wordMassOf d lo hi * 3 ^ (q + d))
        = ((#Gs : ℝ) * wordMassOf d lo hi) * 3 ^ (q + d) := by ring
      _ ≤ (#T * B) * 3 ^ (q + d) := mul_le_mul_of_nonneg_right (hlow.trans hsum) h3.le
      _ = (#Gs : ℝ) * ((5 / 4) * ((hi + 1 - lo : ℕ) : ℝ) * (#T : ℝ)) := by
        rw [hB]
        field_simp
  exact le_of_mul_le_mul_left key hGpos

/-! ## Companions -/

/-- `G` is nonempty (from `exists_lt_pullbackDensity` and `6/7 + 2^-28 < 13/15`). -/
theorem goodSet_nonempty : GoodSet.Nonempty := by
  obtain ⟨y, hy⟩ := exists_lt_pullbackDensity
  have hmargin : ((tailMargin + centralSumMargin : ℚ) : ℝ) < ((13 / 15 : ℚ) : ℝ) :=
    Rat.cast_lt.2 tailMargin_add_centralSumMargin_lt
  rw [Rat.cast_add] at hmargin
  exact ⟨y, hmargin.trans (by convert hy using 1; push_cast; ring)⟩

/-- A nonempty word admissible from an integer `R` forces `3 ∤ R`: the first inverse step
`(2^a R - 1)/3` is an integer. -/
theorem not_three_dvd_of_admissible {R : ℤ} {w : Word} (hw : w ≠ [])
    (h : Admissible (R : ℚ) w) : ¬ 3 ∣ R := by
  obtain ⟨a, v, rfl⟩ := List.exists_cons_of_ne_nil hw
  have h1 : Admissible (R : ℚ) [a] := (admissible_append (u := [a]) (v := v)).1 h |>.1
  obtain ⟨s, hs⟩ := exists_src_eq_int h1
  simp only [src_cons, src_nil, invStep] at hs
  have hq : ((2 ^ (a : ℕ) * R : ℤ) : ℚ) = ((3 * s + 1 : ℤ) : ℚ) := by
    push_cast
    rw [← hs]
    ring
  have hz : 2 ^ (a : ℕ) * R = 3 * s + 1 := by exact_mod_cast hq
  rintro ⟨k, rfl⟩
  have h3 : (3 : ℤ) ∣ 1 := ⟨2 ^ (a : ℕ) * k - s, by linear_combination (-1 : ℤ) * hz⟩
  norm_num at h3

/-- Membership in `T*` is a genuine constraint: no class with `3 ∣ t.val` belongs to `T*`. -/
theorem not_three_dvd_val_of_mem_tStar {t : ResidueGroup (conductor + tsLen)} (ht : t ∈ TStar) :
    ¬ 3 ∣ t.val := by
  obtain ⟨w, hw, hadm, -⟩ := ht
  have hne : w ≠ [] := by
    intro h
    have := hw.1
    rw [h, tsLen] at this
    rw [List.length_nil] at this
    exact (Nat.mul_pos (by norm_num) conductor_pos).ne' this.symm
  have hcast : ((t.val : ℤ) : ℚ) = (t.val : ℚ) := Int.cast_natCast _
  intro h3
  exact not_three_dvd_of_admissible hne (hcast ▸ hadm) (Int.natCast_dvd_natCast.2 h3)

end CollatzPosDens.Level
