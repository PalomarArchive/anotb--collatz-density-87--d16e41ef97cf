module

public import Level.FixedTime.Count

/-!
# Fixed binary time: the schedule

An abstract schedule `σ : Sched` (with `B 0 = S_0`):
* block lengths `B j` (`B 0 = S_0`), radii `r j`, levels `k j`;
* terminal data per generation `J ≥ 1`: `lmax J = ℓmax_J`, `zeta J = ζ_J`, `mT J = m_J`
  (overshoot cap), `dT J ≥ (ℓmax(1/μ - 1) + ζ)/log₂ 3` (bound on the ones of a terminal word).

Derived: `S J = ∑_{j ≤ J} B j`, per-block window `[dminB j, dmaxB j] = [⌈B/2⌉ - r, ⌊B/2⌋ + r]`,
cumulative `dminF`, `dmaxF`, `W J = dmaxF J - dminF J + 1`, the conductor `q = dmaxB 0 + k 0`,
the block families `blk j`, the generation-0 selector `F0` (offset `≤ 3/4`, Lau's prefix class
`[6275]_8`), the generation families `fam J = F0 · blk 1 ⋯ blk J`, the sums
`Z J t = ∑_{w ∈ fam J valid at t} wt(w) ρ_{k_J}(s_w)`, the residue form `Z0fun` of `Z 0`, the
propagation errors `E J` (F3), the terminal errors `Tm J` (T1), and the reachability endpoints
`aR J`, `bR J`.

`Sched.Good σ` lists every numerical property of the schedule used by the analysis. Each field is
a closed inequality about the schedule (no `t`, no `X`), proved for the concrete rows in
`Level/FixedTime/Rows.lean`.
-/

@[expose] public section

open Finset

namespace CollatzPosDens.Level.FixedTime

/-- `S J = ∑_{j ≤ J} B j` for a block-length function (shared with the concrete rows). -/
def sumUpTo (B : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ range (J + 1), B j

/-- Upper end `⌊B/2⌋ + r` of a block window. -/
def winHi (B r : ℕ) : ℕ := (B + 2 * r) / 2

/-- Lower end `⌈B/2⌉ - r` of a block window. -/
def winLo (B r : ℕ) : ℕ := (B + 1 - 2 * r) / 2

/-- The schedule data. -/
structure Sched where
  /-- block lengths; `B 0 = S_0` -/
  B : ℕ → ℕ
  /-- window radii; `r 0 = r_0` -/
  r : ℕ → ℕ
  /-- levels `k_j` -/
  k : ℕ → ℕ
  /-- `ℓmax_J` -/
  lmax : ℕ → ℝ
  /-- `ζ_J` -/
  zeta : ℕ → ℝ
  /-- overshoot cap `m_J` -/
  mT : ℕ → ℕ
  /-- bound on the ones of a terminal word -/
  dT : ℕ → ℕ

namespace Sched

variable (σ : Sched)

/-- `S_J`. -/
def S (J : ℕ) : ℕ := sumUpTo σ.B J

/-- Upper end of the window of block `j`. -/
def dmaxB (j : ℕ) : ℕ := winHi (σ.B j) (σ.r j)

/-- Lower end of the window of block `j`. -/
def dminB (j : ℕ) : ℕ := winLo (σ.B j) (σ.r j)

/-- Largest odd count in generation `J`. -/
def dmaxF (J : ℕ) : ℕ := ∑ j ∈ range (J + 1), σ.dmaxB j

/-- Smallest odd count in generation `J`. -/
def dminF (J : ℕ) : ℕ := ∑ j ∈ range (J + 1), σ.dminB j

/-- Number of odd-count classes `W_J`. -/
def W (J : ℕ) : ℕ := σ.dmaxF J - σ.dminF J + 1

/-- The conductor `q = ⌊S_0/2⌋ + r_0 + k_0`. -/
def q : ℕ := σ.dmaxB 0 + σ.k 0

/-- The block family `V_j`: words of length `B j` with odd count in the window. -/
def blk (j : ℕ) : Finset BWord :=
  (allWords (σ.B j)).filter (fun v => σ.dminB j ≤ ones v ∧ ones v ≤ σ.dmaxB j)

/-- Lau's prefix class `[6275]_8`. -/
noncomputable def r6275 : ResidueGroup 8 := dyadicRed 8 ⟨((6275 : ℤ) : ℚ), by simp⟩

/-- The generation-0 family `F_0`: offset `≤ 3/4`, at least 8 ones, and the offset of the
prefix through the 8th one in the class `[6275]_8`. -/
noncomputable def F0 : Finset BWord :=
  (σ.blk 0).filter (fun v => boff v ≤ 3 / 4 ∧ 8 ≤ ones v ∧ prefixResidue 8 (bgeom v) = r6275)

/-- The generation families `L_J`-candidates: `fam 0 = F0`, `fam (J+1) = fam J · blk (J+1)`. -/
noncomputable def fam (σ : Sched) : ℕ → Finset BWord
  | 0 => σ.F0
  | J + 1 => ((fam σ J) ×ˢ (σ.blk (J + 1))).image (fun p => p.1 ++ p.2)

/-- The term `wt(v) ρ_k([src(v, n)]_k)` if `v` is valid at `n`, and `0` otherwise. -/
noncomputable def bterm (k : ℕ) (n : ℚ) (v : BWord) : ℝ :=
  if BValid n v then (bwt v : ℝ) * refDensity k ((bsrc v n).num : ResidueGroup k) else 0

/-- `Z_J(t) = ∑_{w ∈ L_J(t)} wt(w) ρ_{k_J}(s_w)`. -/
noncomputable def Z (J t : ℕ) : ℝ := ∑ w ∈ σ.fam J, bterm (σ.k J) (t : ℚ) w

/-- `Z_0` as a function on `G_q`. -/
noncomputable def Z0fun (y : ResidueGroup σ.q) : ℝ :=
  ∑ w ∈ σ.F0, bT σ.q (σ.k 0) w (refDensity (σ.k 0)) y

/-- The propagation error `E_J`, with the bootstrap mixing profile `𝔐_b`. -/
noncomputable def E (J : ℕ) : ℝ :=
  (3 / 4 + 2 ^ (-39 : ℤ)) * σ.W J * (mxProfile .b (σ.k J) + mxProfile .b (σ.k (J + 1)) +
    2 * Real.exp (-2 * (σ.r (J + 1) : ℝ) ^ 2 / σ.B (J + 1)))

/-- The terminal error `T_J`. -/
noncomputable def Tm (J : ℕ) : ℝ :=
  (3 / 4 + 2 ^ (-39 : ℤ)) * (2 * σ.W J * mxProfile .b (σ.k J) + 2 ^ (-98 : ℤ))

/-- Lower reachability endpoint `a_J - log₂ t = S_J - dmin_J log₂ 3 + 1`. -/
noncomputable def aR (J : ℕ) : ℝ := σ.S J - σ.dminF J * L3 + 1

/-- Upper reachability endpoint `b_J - log₂ t = S_J - dmax_J log₂ 3 + ℓmax_J`. -/
noncomputable def bR (J : ℕ) : ℝ := σ.S J - σ.dmaxF J * L3 + σ.lmax J

/-- **The numerical properties of a schedule** used by the analysis. -/
structure Good : Prop where
  B_pos : ∀ j, 1 ≤ σ.B j
  rad : ∀ j, 2 * σ.r j ≤ σ.B j
  gate : ∀ J, mxGateLevel ≤ σ.k J
  k_le : ∀ J, σ.k J ≤ σ.k (J + 1) + σ.dmaxB (J + 1)
  /-- (F2) propagation packing -/
  pack : ∀ J, 3 ^ (σ.k (J + 1) + σ.dmaxB (J + 1) + σ.dmaxF J) * 2 ^ 40 ≤ 2 ^ σ.S J
  /-- offsets stay pinned: `wt(prefix) · off(block) ≤ 2^{-(101+J)}` -/
  offTail : ∀ J, 3 ^ (σ.dmaxF J + σ.B (J + 1)) * 2 ^ (101 + J) ≤ 2 ^ (σ.S J + σ.B (J + 1))
  /-- generation-0 clipping `κ_0 ≥ 16` -/
  r0_sq : 8 * σ.B 0 ≤ σ.r 0 ^ 2
  dmin0 : 8 ≤ σ.dminB 0
  lmax_ge : ∀ J, 1 ≤ J → 1 ≤ σ.lmax J
  zeta_le : ∀ J, 1 ≤ J → σ.zeta J ≤ σ.lmax J / mu
  /-- the Hoeffding term of the deficit is `≤ 2^{-m_J}` -/
  hoeff : ∀ J, 1 ≤ J →
    L3 * √((σ.mT J : ℝ) * Real.log 2 * (σ.lmax J / mu)) ≤ mu * σ.zeta J - mu - σ.mT J
  mT_ge : ∀ J, 1 ≤ J → (σ.W J : ℝ) * 2 ^ 100 ≤ 2 ^ σ.mT J
  dT_ge : ∀ J, 1 ≤ J → (σ.lmax J * (1 / mu - 1) + σ.zeta J) / L3 ≤ σ.dT J
  /-- terminal packing -/
  tpack : ∀ J, 1 ≤ J → 3 ^ (σ.k J + σ.dT J + σ.dmaxF J) * 2 ^ 40 ≤ 2 ^ σ.S J
  /-- terminal offsets are negligible against the sources (window) -/
  toff : ∀ J, 1 ≤ J → ∀ N : ℕ, (N : ℝ) ≤ σ.lmax J / mu + σ.zeta J →
    3 ^ N * 3 ^ σ.dmaxF J * 2 ^ 10 ≤ 2 ^ N * 2 ^ σ.S J
  /-- reachability intervals overlap -/
  overlap : ∀ J, 1 ≤ J → σ.aR (J + 1) ≤ σ.bR J
  grow : ∀ J, 1 ≤ J → σ.aR J + 1 ≤ σ.aR (J + 1)
  /-- odd-count excess against the source height -/
  clock : ∀ J, 1 ≤ J → (σ.dmaxF J : ℝ) - σ.S J / 2 + mu * σ.zeta J / L3 ≤
    2 ^ (-52 : ℤ) * (σ.S J - σ.dmaxF J * L3)
  /-- the certified budget with reserve `2^{-10}` -/
  budget : ∀ J, 1 ≤ J → ∑ j ∈ range J, σ.E j + σ.Tm J + 2 ^ (-10 : ℤ) ≤ 8763 / 10000

end Sched

end CollatzPosDens.Level.FixedTime
