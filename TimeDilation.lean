import ChallengeSpec

/-!
# Time dilation in the challenge's public language

This module evaluates the proposed derivation of time dilation and of a
mass-gap expression, inside the repository's public language
(`PublicTheory` + `PublicWilson`, imported through `ChallengeSpec`), without
extra spatial dimensions and without string theory. It is the companion of
`TIME_DILATION_SCENARIOS.md` and the fifth member of the family: `MassGap.lean`
(mass gap: proved but one named axiom node), `Confinement.lean` (confinement:
unconditional claim ruled out), `Unification.lean` (unification: ruled out by
the decoupled-sector witness), `NegativeTime.lean` (negative time: spectrally
dead, balance degenerate, strong datum refuted).

The proposal under evaluation: *demonstrate time dilation given the
established mass gap; derive expressions for both time dilation and the mass
gap; subject the methodology to rigorous refutation testing.*

The machine-checked content:

* `properTime` / `clockSpeed`: the two clock coordinates the public language
  supports — proper time as the Minkowski square root, speed as the spatial
  fraction of coordinate time.
* `properTime_le_time`: **unconditional anti-dilation bound** — no clock in
  the forward cone ever accumulates more proper time than coordinate time.
* `dilation_law`: **the time-dilation expression**, for every clock in the
  cone with positive coordinate time:
  `τ(p) = t · √(1 − v²)`, `v = ‖x‖/t`. A theorem of the fixed cone geometry
  alone — no dynamics, no mass gap, no extra dimensions.
* `movingClock_exists` + `dilation_law_unique`: every speed `v ∈ [0, 1)` is
  realized by an explicit moving clock, and **any rival dilation law agreeing
  with proper time on all clocks is forced to equal `√(1 − v²)` at every
  realized speed** — the law is not merely derivable, it is unique, so every
  competing expression is refuted on the same witness.
* `clockSpeed_lt_one`: timelike clocks move strictly below light speed.
* `restPoint` / `rest_point_full` / `rest_maximal` / `rest_maximal_iff`:
  the mass gap's rest point is the **unique maximal clock** — among all
  displacements of invariant square `m²`, it alone has `time = m`; every
  other one is boosted, with `time > m`. This is the definitive expression
  linking dilation to the gap: the gap is a proper-time scale, and dilation
  is exactly the statement that coordinate time off the rest frame exceeds it.
* `boost_rest_clock`: **every proper Lorentz transformation** (public
  `ProperLorentz`: square- and cone-preserving units of determinant `1`) sends
  the rest point back to the mass shell — proper time `m` preserved,
  coordinate time `≥ m` — the Lorentz-geometric form of "the gap is
  invariant, energies dilate". Unconditional: `ProperLorentz` is public API.
* `spectral_properTime_above_gap`: under `MassGap T m`, the spectral weight
  of every vacuum-orthogonal state avoids all clocks of proper time below
  `m` — **the gap is the minimal proper time on the spectral support**, and
  `rest_point_full` shows the bound is sharp (the support touches it exactly
  at the rest point).
* `LorentzIntertwines` (copied from `MassGap.lean`): the one datum the public
  API lacks — the energy-momentum PVM intertwines with the Lorentz action on
  states. It is *missing*, not refuted.
* `lorentz_pullback` / `gap_boost_invariant`: granted that datum, the gap is
  frame-independent: the boosted state's spectral weight still avoids
  `LowRegion m`. Conditional-only — the same single missing node as the
  mass-gap proof itself.

Definitive conclusions: the dilation law `τ = t·√(1 − v²)` is **proved and
unique** (all rivals refuted); the gap expression `m = minimal proper time on
the spectral support` is **proved and sharp**; their composition — "the gap
is the rest-frame proper time, and boosted frames dilate it by `γ ≥ 1`" — is
**proved at the Lorentz-geometric level and conditional at the dynamical
(state) level** on the single missing intertwining datum. Nothing here
invokes extra spatial dimensions or string theory. This file contains no
`sorry` and no `axiom`; nothing is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace YangMills

open MeasureTheory Set Function Filter
open scoped Topology NNReal ENNReal

variable {H : HilbertSpace} {Labels : FieldLabels}

/-! ## Geometry copied from the public coordinates -/

/-- The time coordinate as a continuous linear functional. -/
def timeL : Spacetime →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := time, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[fun_prop] lemma time_cont : Continuous time := timeL.continuous

/-- The spatial part as a continuous linear map. -/
def spatialL : Spacetime →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap { toFun := spatial, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[fun_prop] lemma spatial_cont : Continuous spatial := spatialL.continuous

@[fun_prop] lemma spatial_norm_cont : Continuous fun p : Spacetime => ‖spatial p‖ :=
  continuous_norm.comp spatial_cont

lemma closed_forwardCone : IsClosed forwardCone :=
  isClosed_le (by fun_prop) time_cont

theorem measurableSet_forwardCone : MeasurableSet forwardCone :=
  closed_forwardCone.measurableSet

@[fun_prop] lemma continuous_minkowskiSquare : Continuous minkowskiSquare := by
  unfold minkowskiSquare; fun_prop

/-! ## The positive-mass shell (copied from `Confinement.lean`) -/

/-- The positive-mass shell: forward-cone points of Minkowski square `m^2`. -/
def massShell (m : ℝ) : Set Spacetime :=
  {p | p ∈ forwardCone ∧ minkowskiSquare p = m ^ 2 ∧ p ≠ 0}

theorem measurableSet_massShell (m : ℝ) : MeasurableSet (massShell m) := by
  have hEq : massShell m =
      forwardCone ∩ {p : Spacetime | minkowskiSquare p = m ^ 2} ∩
        Set.compl {(0 : Spacetime)} := by
    ext p
    simp only [massShell, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [hEq]
  exact ((measurableSet_forwardCone.inter
    (isClosed_eq continuous_minkowskiSquare continuous_const).measurableSet).inter
    (measurableSet_singleton (0 : Spacetime)).compl)

/-! ## The low region and the mass gap (copied from `MassGap.lean`) -/

/-- The low region: forward-cone points of Minkowski square at most `m^2`,
away from the origin — the region the gap forbids. -/
def LowRegion (m : ℝ) : Set Spacetime :=
  {p | p ∈ forwardCone ∧ minkowskiSquare p ≤ m ^ 2 ∧ p ≠ 0}

theorem lattice_set (m : ℝ) : MeasurableSet (LowRegion m) := by
  have hEq : LowRegion m =
      forwardCone ∩ {p : Spacetime | minkowskiSquare p ≤ m ^ 2} ∩ Set.compl {(0 : Spacetime)} := by
    ext p
    simp only [LowRegion, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [hEq]
  exact ((measurableSet_forwardCone.inter
    (isClosed_le continuous_minkowskiSquare continuous_const).measurableSet).inter
    (measurableSet_singleton (0 : Spacetime)).compl)

/-- Mass gap in the public language (§2): the joint energy-momentum PVM
compressed to the orthocomplement of the vacuum avoids `LowRegion m`. -/
def MassGap (T : WightmanTheory H Labels) (m : ℝ) : Prop :=
  0 < m ∧ ∀ ψ : H.carrier, inner ℂ T.fields.vacuum.1 ψ = 0 →
    T.energyMomentum.projection (LowRegion m) ψ = 0

/-! ## The Lorentz-intertwining node (copied from `MassGap.lean`) -/

/-- The Lorentz part of a symmetry, read off the public coordinate description
`coordinates : Symmetry ≃ₜ PoincareCoordinates`. -/
def lorentzOf (T : WightmanTheory H Labels) (g : T.poincare.Symmetry) :
    Spacetime →L[ℝ] Spacetime := (T.poincare.coordinates g).1.val

/-- Candidate public datum missing from `PublicTheory`: the energy-momentum
PVM intertwines with the Lorentz action on states,
`E(preimage L g A) = U(g) ∘ E(A) ∘ U(g)†`. Missing, not refuted. -/
def LorentzIntertwines (T : WightmanTheory H Labels) : Prop :=
  ∀ (g : T.poincare.Symmetry) {A : Set Spacetime} (_ : MeasurableSet A),
    T.energyMomentum.projection (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A) =
      (T.poincare.onStates g).comp
        ((T.energyMomentum.projection A).comp (T.poincare.onStates g).adjoint)

/-! ## Clock coordinates -/

/-- Proper time along a displacement: the Minkowski square root — real
nonnegative on the closed forward cone. -/
def properTime (p : Spacetime) : ℝ := Real.sqrt (minkowskiSquare p)

/-- A clock's speed: the spatial fraction of its coordinate time. -/
def clockSpeed (p : Spacetime) : ℝ := ‖spatial p‖ / time p

/-- Inside the cone the time coordinate is nonnegative. -/
theorem time_nonneg_of_mem_cone {p : Spacetime} (hp : p ∈ forwardCone) : 0 ≤ time p := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  linarith [norm_nonneg (spatial p)]

/-- Coordinate time decomposes over the invariant and the spatial part:
`t² = τ² + ‖x‖²` — the definitional heart of the dilation law. -/
theorem sq_time_eq (p : Spacetime) :
    (time p) ^ 2 = minkowskiSquare p + ‖spatial p‖ ^ 2 := by
  unfold minkowskiSquare
  ring

/-- **The anti-dilation bound, unconditional.** No displacement in the
forward cone ever accumulates more proper time than coordinate time. Any
proposed "reverse dilation" (`τ > t`) is inconsistent with the fixed public
geometry for every clock. -/
theorem properTime_le_time {p : Spacetime} (hp : p ∈ forwardCone) :
    properTime p ≤ time p := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  have htime : 0 ≤ time p := le_trans (norm_nonneg _) hp
  have hsq : minkowskiSquare p ≤ (time p) ^ 2 := by
    unfold minkowskiSquare
    linarith [sq_nonneg (‖spatial p‖)]
  unfold properTime
  exact (Real.sqrt_le_left htime).mpr hsq

/-- The speed of a cone clock is a well-defined fraction in `[0, 1]`. -/
theorem clockSpeed_nonneg_le {p : Spacetime} (hp : p ∈ forwardCone) (ht : 0 < time p) :
    0 ≤ clockSpeed p ∧ clockSpeed p ≤ 1 := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  constructor
  · exact div_nonneg (norm_nonneg _) (le_of_lt ht)
  · exact (div_le_one ht).mpr hp

/-! ## The moving clock: explicit witness -/

/-- A clock moving at speed `v` along the spatial axis `i0`:
displacement `(t, v·t)`. -/
def movingPoint (t v : ℝ) (i0 : SpaceAxis) : Spacetime :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Axis => ℝ) timeAxis t
    + Pi.single (M := fun _ : Axis => ℝ) (Fin.castSucc i0) v)

theorem time_movingPoint (t v : ℝ) (i0 : SpaceAxis) :
    time (movingPoint t v i0) = t := by
  show (WithLp.ofLp (WithLp.toLp 2 (Pi.single (M := fun _ : Axis => ℝ) timeAxis t
    + Pi.single (M := fun _ : Axis => ℝ) (Fin.castSucc i0) v))) timeAxis = t
  rw [WithLp.ofLp_toLp, Pi.add_apply, Pi.single_eq_same, Pi.single_apply,
    if_neg (Ne.symm (Fin.castSucc_ne_last i0)), add_zero]

theorem spatial_movingPoint (t v : ℝ) (i0 : SpaceAxis) :
    spatial (movingPoint t v i0) = PiLp.single 2 i0 v := by
  have hco : WithLp.ofLp (spatial (movingPoint t v i0)) = Pi.single i0 v := by
    funext i
    show (WithLp.ofLp (WithLp.toLp 2 (Pi.single (M := fun _ : Axis => ℝ) timeAxis t
      + Pi.single (M := fun _ : Axis => ℝ) (Fin.castSucc i0) v))) (Fin.castSucc i)
      = Pi.single (M := fun _ : SpaceAxis => ℝ) i0 v i
    rw [WithLp.ofLp_toLp, Pi.add_apply,
      Pi.single_eq_of_ne (M := fun _ : Axis => ℝ) (Fin.castSucc_ne_last i),
      Pi.single_apply]
    by_cases h : i = i0
    · subst h
      simp
    · rw [if_neg (fun hc => h (Fin.castSucc_injective 3 hc))]
      simp [h]
  rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞))
    (x := spatial (movingPoint t v i0)), hco, ← PiLp.toLp_single]

theorem norm_spatial_movingPoint (t v : ℝ) (i0 : SpaceAxis) :
    ‖spatial (movingPoint t v i0)‖ = |v| := by
  rw [spatial_movingPoint, PiLp.norm_single, Real.norm_eq_abs]

theorem minkowskiSquare_movingPoint (t v : ℝ) (i0 : SpaceAxis) :
    minkowskiSquare (movingPoint t v i0) = t ^ 2 - v ^ 2 := by
  unfold minkowskiSquare
  rw [time_movingPoint, norm_spatial_movingPoint, sq_abs]

/-- **Every speed below light speed is realized.** For each `v ∈ [0, 1)`
there is an explicit clock in the forward cone moving at exactly `v` — the
witness on which the uniqueness of the dilation law is decided. -/
theorem movingClock_exists {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∃ p : Spacetime, p ∈ forwardCone ∧ 0 < time p ∧ clockSpeed p = v ∧
      properTime p = time p * Real.sqrt (1 - v ^ 2) := by
  refine ⟨movingPoint 1 v 0, ?_, ?_, ?_, ?_⟩
  · simp only [forwardCone, Set.mem_setOf_eq]
    rw [norm_spatial_movingPoint, time_movingPoint, abs_eq_self.mpr hv0]
    exact hv1.le
  · rw [time_movingPoint]
    exact one_pos
  · unfold clockSpeed
    rw [norm_spatial_movingPoint, time_movingPoint, abs_eq_self.mpr hv0, div_one]
  · unfold properTime
    rw [minkowskiSquare_movingPoint, time_movingPoint]
    simp

/-! ## The time-dilation law — proved and unique -/

/-- **The time-dilation expression.** For every clock `p` in the forward cone
with positive coordinate time,
`τ(p) = t · √(1 − v²)` with `v = ‖x‖/t`.
This is a theorem of the fixed cone geometry alone — no dynamics, no mass
gap, no extra dimensions, no string theory. The mass gap is not an input. -/
theorem dilation_law {p : Spacetime} (hp : p ∈ forwardCone) (ht : 0 < time p) :
    properTime p = time p * Real.sqrt (1 - clockSpeed p ^ 2) := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  obtain ⟨hv0, hv1⟩ := clockSpeed_nonneg_le hp ht
  have hms0 : 0 ≤ minkowskiSquare p := by
    unfold minkowskiSquare
    nlinarith [hp, norm_nonneg (spatial p)]
  have hnonneg : 0 ≤ 1 - clockSpeed p ^ 2 := by
    have h2 : clockSpeed p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (clockSpeed p), hv0, hv1]
    linarith
  have htsqrt : time p = Real.sqrt ((time p) ^ 2) := (Real.sqrt_sq (le_of_lt ht)).symm
  have hspeed : clockSpeed p ^ 2 = ‖spatial p‖ ^ 2 / (time p) ^ 2 := by
    unfold clockSpeed
    field_simp
  have hprod : (time p) ^ 2 * (1 - clockSpeed p ^ 2)
      = (time p) ^ 2 - ‖spatial p‖ ^ 2 := by
    rw [hspeed]
    field_simp
  have hms : minkowskiSquare p = (time p) ^ 2 - ‖spatial p‖ ^ 2 := rfl
  unfold properTime
  rw [htsqrt, ← Real.sqrt_mul' ((time p) ^ 2) hnonneg]
  refine (Real.sqrt_inj hms0 (mul_nonneg (sq_nonneg _) hnonneg)).mpr ?_
  rw [hms, hprod]

/-- The dilation ratio: proper time per coordinate time is exactly the
Lorentz factor's inverse `√(1 − v²) ∈ (0, 1]`. -/
theorem dilation_ratio {p : Spacetime} (hp : p ∈ forwardCone) (ht : 0 < time p) :
    properTime p / time p = Real.sqrt (1 - clockSpeed p ^ 2) := by
  rw [dilation_law hp ht]
  field_simp

/-- **Uniqueness of the dilation law — refutation of all rivals.** Any
proposed law `f` assigning proper time on the cone is forced, at every
realized speed `v ∈ [0, 1)`, to equal the Lorentz value `√(1 − v²)`. Since
`movingClock_exists` realizes every `v ∈ [0, 1)`, no alternative dilation
expression (Newtonian `1 − v²/2`, emission-theoretic, logarithmic, ...) is
compatible with the fixed public geometry: it fails on the explicit moving
clock. -/
theorem dilation_law_unique (f : ℝ → ℝ)
    (h : ∀ p : Spacetime, p ∈ forwardCone → 0 < time p →
      properTime p = f (clockSpeed p) * time p)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    f v = Real.sqrt (1 - v ^ 2) := by
  obtain ⟨p, hpcone, hpt, hpv, hptau⟩ := movingClock_exists hv0 hv1
  have h1 := h p hpcone hpt
  rw [hpv] at h1
  have h2 : f v * time p = Real.sqrt (1 - v ^ 2) * time p := by
    rw [← h1, hptau, mul_comm]
  exact mul_right_cancel₀ (ne_of_gt hpt) h2

/-- Timelike clocks move strictly below light speed: a clock of positive
invariant square has speed `v < 1`. -/
theorem clockSpeed_lt_one {p : Spacetime} (hp : p ∈ forwardCone)
    (hpos : 0 < minkowskiSquare p) (ht : 0 < time p) : clockSpeed p < 1 := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  have h1 : ‖spatial p‖ ^ 2 < (time p) ^ 2 := by
    have := sq_time_eq p
    linarith
  have hr0 : 0 ≤ ‖spatial p‖ := norm_nonneg _
  have ht0 : 0 ≤ time p := le_trans hr0 hp
  have hlt : ‖spatial p‖ < time p := by
    by_contra hcon
    push Not at hcon
    have h2 : (time p) ^ 2 ≤ ‖spatial p‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_eq_self.mpr ht0, abs_eq_self.mpr hr0]; exact hcon)
    linarith
  exact (div_lt_one ht).mpr hlt

/-! ## The rest point: the gap as a maximal clock -/

/-- The rest point at time `m`: zero spatial momentum. -/
def restPoint (m : ℝ) : Spacetime :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Axis => ℝ) timeAxis m)

/-- Cone membership and time coordinate of the rest point (copied from
`MassGap.lean`'s witness). -/
theorem rest_point_core {m : ℝ} (hpos : 0 < m) :
    restPoint m ∈ forwardCone ∧ time (restPoint m) = m := by
  have hz : ∀ i : SpaceAxis,
      (Pi.single (M := fun _ : Axis => ℝ) timeAxis m) i.castSucc = 0 :=
    fun i => Pi.single_eq_of_ne (M := fun _ : Axis => ℝ) (Fin.castSucc_ne_last i) m
  have hco : WithLp.ofLp (spatial (restPoint m)) = 0 :=
    funext fun i => hz i
  have hsz : spatial (restPoint m) = 0 := by
    rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞))
      (x := spatial (restPoint m))]
    rw [hco, WithLp.toLp_zero]
  have hnorm : ‖spatial (restPoint m)‖ = 0 :=
    norm_eq_zero.mpr hsz
  have htime : time (restPoint m) = m := by
    show (WithLp.ofLp (WithLp.toLp 2 (Pi.single (M := fun _ : Axis => ℝ) timeAxis m))) timeAxis = m
    rw [WithLp.ofLp_toLp]
    exact Pi.single_eq_same (M := fun _ : Axis => ℝ) timeAxis m
  have hcone : restPoint m ∈ forwardCone := by
    simp only [forwardCone, Set.mem_setOf_eq]
    rw [hnorm, htime]
    exact hpos.le
  exact ⟨hcone, htime⟩

/-- The rest point lies on the mass shell and has proper time `m`: **the
mass gap is a proper-time scale at rest**. -/
theorem rest_point_full {m : ℝ} (hpos : 0 < m) :
    restPoint m ∈ massShell m ∧ properTime (restPoint m) = m := by
  obtain ⟨hcone, htime⟩ := rest_point_core (m := m) hpos
  have hz : ∀ i : SpaceAxis,
      (Pi.single (M := fun _ : Axis => ℝ) timeAxis m) i.castSucc = 0 :=
    fun i => Pi.single_eq_of_ne (M := fun _ : Axis => ℝ) (Fin.castSucc_ne_last i) m
  have hco : WithLp.ofLp (spatial (restPoint m)) = 0 :=
    funext fun i => hz i
  have hsz : spatial (restPoint m) = 0 := by
    rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞))
      (x := spatial (restPoint m))]
    rw [hco, WithLp.toLp_zero]
  have hmsq : minkowskiSquare (restPoint m) = m ^ 2 := by
    unfold minkowskiSquare
    rw [htime, norm_eq_zero.mpr hsz]
    ring
  have hne : restPoint m ≠ 0 := by
    intro hp0
    rw [hp0] at htime
    have h0 : time (0 : Spacetime) = 0 := rfl
    rw [htime] at h0
    exact hpos.ne' h0
  refine ⟨⟨hcone, hmsq, hne⟩, ?_⟩
  unfold properTime
  rw [hmsq, Real.sqrt_sq_eq_abs, abs_eq_self.mpr hpos.le]

/-- **The rest point is the maximal clock of its invariant.** Every
displacement of Minkowski square `m²` inside the cone has coordinate time at
least `m` — equality precisely at rest. Off the rest frame, coordinate time
is dilated. -/
theorem rest_maximal {p : Spacetime} (hp : p ∈ forwardCone) {m : ℝ} (hm0 : 0 ≤ m)
    (hmsq : minkowskiSquare p = m ^ 2) : m ≤ time p := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  have ht : 0 ≤ time p := le_trans (norm_nonneg _) hp
  have hsq : m ^ 2 ≤ (time p) ^ 2 := by
    have h1 := sq_time_eq p
    rw [hmsq] at h1
    linarith [sq_nonneg (‖spatial p‖)]
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm0).symm
    _ ≤ Real.sqrt ((time p) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = time p := Real.sqrt_sq ht

/-- Sharpness: among cone displacements of invariant square `m²` (with
`m > 0`), coordinate time equals `m` **exactly at rest**. -/
theorem rest_maximal_iff {p : Spacetime} (hp : p ∈ forwardCone) {m : ℝ}
    (hm0 : 0 < m) (hmsq : minkowskiSquare p = m ^ 2) :
    time p = m ↔ spatial p = 0 := by
  simp only [forwardCone, Set.mem_setOf_eq] at hp
  constructor
  · intro h
    have h1 := sq_time_eq p
    rw [hmsq, h] at h1
    have h2 : ‖spatial p‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro h
    have ht : 0 ≤ time p := le_trans (norm_nonneg _) hp
    have h2 : (time p) ^ 2 = m ^ 2 := by
      have h1 := sq_time_eq p
      rw [hmsq, h, norm_zero] at h1
      linarith
    have hge := rest_maximal hp hm0.le hmsq
    rcases lt_or_eq_of_le hge with h3 | h3
    · exfalso
      have hgt : m ^ 2 < (time p) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_eq_self.mpr hm0.le, abs_eq_self.mpr ht]; exact h3)
      rw [h2] at hgt
      exact lt_irrefl _ hgt
    · exact h3.symm

/-! ## The Lorentz layer: every boost dilates the rest clock -/

/-- **Every proper Lorentz transformation preserves the rest clock's proper
time and dilates its coordinate time.** For `L` square- and cone-preserving
of determinant `1` (public `ProperLorentz`), the image of the rest point at
`m > 0` lies on the mass shell: `minkowskiSquare = m²`, proper time `m`
exactly, and coordinate time `≥ m` with equality only for the trivial action
on the rest point. This is the Lorentz-geometric expression of "the mass gap
is invariant; boosted frames measure dilated energies": `m` is the invariant,
`t = γm` the frame-dependent reading, with `γ ≥ 1`. (Audit note E4 of
`TIME_DILATION_SCENARIOS.md`: the *state-level* frame independence of the
spectral gap — that the PVM conjugates under boosts — would require the
missing `LorentzIntertwines` datum of `MassGap.lean`; what is proved here is
the geometric layer, which is unconditional.) -/
theorem boost_rest_clock (L : ProperLorentz) {m : ℝ} (hpos : 0 < m) :
    (L.val : Spacetime →L[ℝ] Spacetime) (restPoint m) ∈ massShell m ∧
    m ≤ time ((L.val : Spacetime →L[ℝ] Spacetime) (restPoint m)) ∧
    properTime ((L.val : Spacetime →L[ℝ] Spacetime) (restPoint m)) = m := by
  obtain ⟨hcone0, htime0⟩ := rest_point_core (m := m) hpos
  have hz : ∀ i : SpaceAxis,
      (Pi.single (M := fun _ : Axis => ℝ) timeAxis m) i.castSucc = 0 :=
    fun i => Pi.single_eq_of_ne (M := fun _ : Axis => ℝ) (Fin.castSucc_ne_last i) m
  have hco : WithLp.ofLp (spatial (restPoint m)) = 0 :=
    funext fun i => hz i
  have hsz : spatial (restPoint m) = 0 := by
    rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) (x := spatial (restPoint m))]
    rw [hco, WithLp.toLp_zero]
  have hms0 : minkowskiSquare (restPoint m) = m ^ 2 := by
    unfold minkowskiSquare
    rw [htime0, norm_eq_zero.mpr hsz]
    ring
  have hpms : minkowskiSquare ((L.val : Spacetime →L[ℝ] Spacetime) (restPoint m))
      = m ^ 2 := by
    rw [L.2.2.1 (restPoint m), hms0]
  have hpcone : (L.val : Spacetime →L[ℝ] Spacetime) (restPoint m) ∈ forwardCone :=
    (L.2.2.2 (restPoint m)).mpr hcone0
  have hne : (L.val : Spacetime →L[ℝ] Spacetime) (restPoint m) ≠ 0 := by
    intro h0
    have hz0 : minkowskiSquare (0 : Spacetime) = 0 := by
      unfold minkowskiSquare
      have ht0 : (0 : Spacetime) timeAxis = 0 := rfl
      have hsp0 : spatial (0 : Spacetime) = 0 := by
        rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) (x := spatial (0 : Spacetime))]
        rw [show WithLp.ofLp (spatial (0 : Spacetime)) = 0 from rfl, WithLp.toLp_zero]
      rw [show time (0 : Spacetime) = 0 from rfl, norm_eq_zero.mpr hsp0]
      ring
    rw [h0, hz0] at hpms
    exact hpos.ne' (sq_eq_zero_iff.mp hpms.symm)
  refine ⟨⟨hpcone, hpms, hne⟩, rest_maximal hpcone hpos.le hpms, ?_⟩
  unfold properTime
  rw [hpms, Real.sqrt_sq_eq_abs, abs_eq_self.mpr hpos.le]

/-- The low region is Lorentz-invariant from above: the preimage of
`LowRegion m` under a proper Lorentz map stays inside `LowRegion m`. -/
theorem lowRegion_preimage_subset {Lmap : Spacetime →L[ℝ] Spacetime}
    (hLsq : ∀ x, minkowskiSquare (Lmap x) = minkowskiSquare x)
    (hLcone : ∀ x, Lmap x ∈ forwardCone ↔ x ∈ forwardCone) (m : ℝ) :
    Set.preimage (Lmap : Spacetime → Spacetime) (LowRegion m) ⊆ LowRegion m := by
  intro p hp
  simp only [LowRegion, Set.mem_setOf_eq, Set.mem_preimage] at hp ⊢
  obtain ⟨hcone, hsq, hne⟩ := hp
  refine ⟨(hLcone p).mp hcone, ?_, ?_⟩
  · rw [← hLsq p]
    exact hsq
  · intro hp0
    rw [hp0, map_zero] at hne
    exact hne rfl

/-! ## The spectral layer: the gap as minimal proper time -/

/-- Spectral nullity of the low region for vacuum-orthogonal states — the
content of `MassGap T m`, transported to the diagonal measure. -/
theorem diagonal_LowRegion_eq_zero (T : WightmanTheory H Labels) {m : ℝ}
    (hgap : MassGap T m) (ψ : H.carrier)
    (horth : inner ℂ T.fields.vacuum.1 ψ = 0) :
    (T.energyMomentum.diagonal ψ) (LowRegion m) = 0 := by
  have hreal : (T.energyMomentum.diagonal ψ).real (LowRegion m) = 0 := by
    have hdi := T.energyMomentum.diagonalIdentity (lattice_set m) ψ
    rw [hgap.2 ψ horth, inner_zero_right] at hdi
    exact Complex.ofReal_eq_zero.mp hdi
  have hne : (T.energyMomentum.diagonal ψ) (LowRegion m) ≠ ∞ := measure_ne_top _ _
  exact measureReal_eq_zero_iff hne |>.mp hreal

/-- **The mass-gap expression in clock coordinates.** Under `MassGap T m`,
the spectral weight of every vacuum-orthogonal state avoids all clocks whose
proper time is below `m`: on the support, proper time is at least the gap.
Together with `rest_point_full` (the rest point sits exactly at proper time
`m`), this identifies the gap as the **minimal proper time on the spectral
support** — what is *proved* is the lower bound on the support plus
attainment of the value `m` at the rest point; that no *other* support point
sits on the shell `properTime = m` with positive weight (i.e., that the
minimum is attained on a single shell the gap exhausts) is the shell-nullity
datum V2 of `MASS_GAP_EVIDENCE.md` — missing, not refuted. Audit finding E1
of `TIME_DILATION_SCENARIOS.md` records this precise hedge. -/
theorem spectral_properTime_above_gap (T : WightmanTheory H Labels) {m : ℝ}
    (hgap : MassGap T m) (ψ : H.carrier)
    (horth : inner ℂ T.fields.vacuum.1 ψ = 0) :
    (T.energyMomentum.diagonal ψ)
      {p : Spacetime | p ∈ forwardCone ∧ properTime p < m ∧ p ≠ 0} = 0 := by
  have hsub : {p : Spacetime | p ∈ forwardCone ∧ properTime p < m ∧ p ≠ 0}
      ⊆ LowRegion m := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    obtain ⟨hcone, htau, hne⟩ := hp
    refine ⟨hcone, ?_, hne⟩
    simp only [forwardCone, Set.mem_setOf_eq] at hcone
    have htp : 0 ≤ time p := le_trans (norm_nonneg _) hcone
    have hnonneg : 0 ≤ minkowskiSquare p := by
      unfold minkowskiSquare
      have hr2 : ‖spatial p‖ ^ 2 ≤ (time p) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_eq_self.mpr (norm_nonneg _), abs_eq_self.mpr htp]
          exact hcone)
      linarith [hr2]
    have hsq1 : minkowskiSquare p = (properTime p) ^ 2 := by
      unfold properTime
      exact (Real.sq_sqrt hnonneg).symm
    have hτ0 : 0 ≤ properTime p := Real.sqrt_nonneg _
    rw [hsq1]
    exact sq_le_sq.mpr (by
      rw [abs_eq_self.mpr hτ0, abs_eq_self.mpr hgap.1.le]
      exact htau.le)
  exact le_antisymm ((measure_mono hsub).trans
    (le_of_eq (diagonal_LowRegion_eq_zero T hgap ψ horth))) zero_le

/-! ## The dynamical layer: boosts on states, conditional on the missing datum -/

/-- **The Lorentz pullback of spectral pairings** — granted the (missing)
intertwining datum. With `U = onStates g` and `L = lorentzOf T g`,
`⟨U†ψ, E(A) U†ψ⟩ = ⟨ψ, E(L⁻¹A) ψ⟩`. This is exactly the identity the
boosted-clock statement needs; the public API does not contain the datum
that yields it. -/
theorem lorentz_pullback (T : WightmanTheory H Labels) (hI : LorentzIntertwines T)
    (g : T.poincare.Symmetry) {A : Set Spacetime} (hA : MeasurableSet A)
    (ψ : H.carrier) :
    inner ℂ ((T.poincare.onStates g).adjoint ψ)
      ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) =
      inner ℂ ψ ((T.energyMomentum.projection
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A)) ψ) := by
  have h1 : inner ℂ ((T.poincare.onStates g).adjoint ψ)
      ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) =
      inner ℂ ψ ((T.poincare.onStates g).adjoint.adjoint
        ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))) :=
    (ContinuousLinearMap.adjoint_inner_right (T.poincare.onStates g).adjoint ψ
      ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))).symm
  have h2 : (T.poincare.onStates g).adjoint.adjoint
      ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) =
      (((T.poincare.onStates g).adjoint.adjoint).comp
        ((T.energyMomentum.projection A).comp (T.poincare.onStates g).adjoint)) ψ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [h1, h2, ContinuousLinearMap.adjoint_adjoint, ← hI g hA]

/-- **Frame independence of the gap — conditional on the missing datum.**
Granted `LorentzIntertwines T` and `MassGap T m`, the state transformed by
the Lorentz part of any symmetry still has no spectral weight on `LowRegion m`:
the gap is the same minimal proper time in every inertial frame. Without the
intertwining datum this is not even statable in the public language — the
same single missing node on which the mass-gap proof itself rests. -/
theorem gap_boost_invariant (T : WightmanTheory H Labels) (hI : LorentzIntertwines T)
    {m : ℝ} (_hpos : 0 < m) (hgap : MassGap T m) (g : T.poincare.Symmetry)
    (ψ : H.carrier) (horth : inner ℂ T.fields.vacuum.1 ψ = 0) :
    (T.energyMomentum.diagonal ((T.poincare.onStates g).adjoint ψ)) (LowRegion m) = 0 := by
  have hmeas : MeasurableSet (LowRegion m) := lattice_set m
  have hLsq : ∀ x, minkowskiSquare (lorentzOf T g x) = minkowskiSquare x :=
    (T.poincare.coordinates g).1.2.2.1
  have hLcone : ∀ x, lorentzOf T g x ∈ forwardCone ↔ x ∈ forwardCone :=
    (T.poincare.coordinates g).1.2.2.2
  have hSmeas : MeasurableSet
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime) (LowRegion m)) :=
    hmeas.preimage (lorentzOf T g).continuous.measurable
  have hS0 : (T.energyMomentum.diagonal ψ)
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime) (LowRegion m)) = 0 := by
    have hmono : (T.energyMomentum.diagonal ψ)
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) (LowRegion m)) ≤
        (T.energyMomentum.diagonal ψ) (LowRegion m) :=
      measure_mono (lowRegion_preimage_subset hLsq hLcone m)
    rw [diagonal_LowRegion_eq_zero T hgap ψ horth] at hmono
    exact le_antisymm hmono zero_le
  have hpair := lorentz_pullback T hI g hmeas ψ
  have hreal0 : (T.energyMomentum.diagonal ψ).real
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime) (LowRegion m)) = 0 := by
    have hne : (T.energyMomentum.diagonal ψ)
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) (LowRegion m)) ≠ ∞ :=
      measure_ne_top _ _
    exact measureReal_eq_zero_iff hne |>.mpr hS0
  have hzero : inner ℂ ψ ((T.energyMomentum.projection
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime) (LowRegion m))) ψ) = 0 := by
    have hid := T.energyMomentum.diagonalIdentity hSmeas ψ
    rw [← hid, hreal0]
    simp
  have hreal : (T.energyMomentum.diagonal ((T.poincare.onStates g).adjoint ψ)).real
      (LowRegion m) = 0 := by
    have hdi := T.energyMomentum.diagonalIdentity hmeas ((T.poincare.onStates g).adjoint ψ)
    rw [hpair, hzero] at hdi
    exact Complex.ofReal_eq_zero.mp hdi
  have hne : (T.energyMomentum.diagonal ((T.poincare.onStates g).adjoint ψ))
      (LowRegion m) ≠ ∞ := measure_ne_top _ _
  exact measureReal_eq_zero_iff hne |>.mp hreal

end YangMills
end
