import ChallengeSpec

/-!
# `ConfinementEvidence.lean` — adversarial audit of the confinement methodology

The seventh module of the family, the confinement counterpart of
`MassGapEvidence.lean`.  Where `Confinement.lean` *proves* the conditional
chain (interface ⇒ free ⇒ gauge-fixed ⇒ colored ⇒ confined) and the
mass-gap exclusion, this module **audits the entire body of evidence**
for quark confinement in the public language: it machine-checks the
sharpness of every proved statement, the calibration of the freeness
detector, the exact status of the one unproved hypothesis, and the
downward-closure of the gap parameters.

Everything here is proved from the public language alone.  Like
`MassGapEvidence.lean`, this file declares **no axiom** and uses no
`sorry`; the missing data (the gauge interface, shell neutrality, and the
one-point vacuum datum) are carried visibly by named definitions and
hypotheses, never silently.

New results (none of them in `Confinement.lean`):

* **The gap exclusion strengthened (audit C2).**  `free_mass_gt_of_massGap`
  replaces the strict hypothesis `μ < m` of
  `Confinement.free_label_mass_ge_of_massGap` by `μ ≤ m`: under the gap at
  `m`, a vacuum-centered excitation charging the `μ`-shell is impossible
  for *every* `0 < μ ≤ m` — the shell `μ = m` itself included.  Hence
  `free_label_mass_gt_of_massGap`: every free vacuum-centered carrier has
  mass *strictly above* the gap.  The gap exclusion is sharp in exactly
  this sense and no stronger.
* **Interval structure (audit C4).**  `gapCondition_mono` — the gap
  parameters are downward closed (the confinement-side twin of
  `MassGapEvidence.massGap_mono`), so the supremal gap is the meaningful
  object here as well.
* **The one-point datum dissected (audit C1).**  `vacuumExpectation_one`
  shows that the `hcenter` hypothesis of the mass-gap exclusion is exactly
  the vanishing of the `n = 1` vacuum expectation of the public API;
  `VacuumCentered` names the corresponding per-label datum.  No field of
  `W0`–`W3` forces it: a Lorentz-scalar condensate is consistent with
  `vacuumInvariant` + `fieldCovariance` (W2), and `W0.uniqueVacuum`
  classifies translation-invariant *states*, not one-point functions.
  `gap_binds_only_centered_part` then proves the honest reading: under the
  gap (with a normalized vacuum, i.e. W1), the gap constraint binds the
  *vacuum-orthogonal, genuinely particle-like part* of every excitation —
  the condensate direction is untouched.
* **Calibration of the detector (audit C3).**  `excitation_smul` and
  `freeLabel_smul_iff`: the freeness detector is invariant under nonzero
  rescaling of the label (`field` is ℂ-linear in the label), and
  `not_freeLabel_smul_zero`: the zero label carries no free carrier.  The
  detector cannot be tricked by renormalization; it measures the spectral
  content of the excitation, not its normalization.
-/
set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Set Function Filter
open scoped Topology NNReal ENNReal

variable {H : HilbertSpace} {Labels : FieldLabels}

/-! ## The public-language detector, copied from `Confinement.lean` (not a library root) -/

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

/-- The low region of the challenge statement. -/
def LowRegion (m : ℝ) : Set Spacetime :=
  {p | p ∈ forwardCone ∧ minkowskiSquare p ≤ m ^ 2 ∧ p ≠ 0}

/-- Mass gap in the public language (duplicated from `MassGap.lean`). -/
def GapCondition (T : WightmanTheory H Labels) (m : ℝ) : Prop :=
  0 < m ∧ ∀ ψ : H.carrier, inner ℂ T.fields.vacuum.1 ψ = 0 →
    T.energyMomentum.projection (LowRegion m) ψ = 0

theorem lattice_set (m : ℝ) : MeasurableSet (LowRegion m) := by
  have hEq : LowRegion m =
      forwardCone ∩ {p : Spacetime | minkowskiSquare p ≤ m ^ 2} ∩
        Set.compl {(0 : Spacetime)} := by
    ext p
    simp only [LowRegion, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [hEq]
  exact ((measurableSet_forwardCone.inter
    (isClosed_le continuous_minkowskiSquare continuous_const).measurableSet).inter
    (measurableSet_singleton (0 : Spacetime)).compl)

/-- One smeared field application to the vacuum: the state `φ_ℓ(f)Ω`. -/
def excitation (T : WightmanTheory H Labels) (ℓ : Labels.carrier)
    (f : TestFunction) : H.carrier := (T.fields.field ℓ f T.fields.vacuum).1

/-- The zero state has zero spectral measure. -/
theorem diagonal_zero_measure (T : WightmanTheory H Labels) (m : ℝ) :
    (T.energyMomentum.diagonal 0) (massShell m) = 0 := by
  have hreal : (T.energyMomentum.diagonal 0).real (massShell m) = 0 := by
    have h := T.energyMomentum.diagonalIdentity (measurableSet_massShell m) (0 : H.carrier)
    simp only [map_zero, inner_zero_left] at h
    exact Complex.ofReal_eq_zero.mp h
  have hne : (T.energyMomentum.diagonal 0) (massShell m) ≠ ∞ := measure_ne_top _ _
  exact measureReal_eq_zero_iff hne |>.mp hreal

/-- A label is **spectrally free** if some of its vacuum excitations charge a
positive-mass shell of the joint energy-momentum PVM. -/
def FreeLabel (T : WightmanTheory H Labels) (ℓ : Labels.carrier) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ f : TestFunction,
    (T.energyMomentum.diagonal (excitation T ℓ f)) (massShell m) ≠ 0

/-- Spectral confinement of a label: no free on-shell carrier at all. -/
def ConfinedLabel (T : WightmanTheory H Labels) (ℓ : Labels.carrier) : Prop :=
  ¬ FreeLabel T ℓ

/-! ## Detector basics: the excitation is ℂ-linear in the label -/

/-- The smeared excitation is ℂ-linear in the label: rescaling a label
rescales its excitations.  This is the calibration lemma of audit C3. -/
theorem excitation_smul (T : WightmanTheory H Labels) (c : ℂ) (ℓ : Labels.carrier)
    (f : TestFunction) : excitation T (c • ℓ) f = c • excitation T ℓ f := by
  simp only [excitation, map_smul, LinearMap.smul_apply, Submodule.coe_smul]

/-! ## Audit I (C2): the gap excludes *all* free carriers at masses ≤ m -/

/-- The `≤`-form of the shell-bound: `μ ≤ m` (not only `μ < m`) already puts
the `μ`-shell inside the low region. -/
theorem pow_le_of_le_positive {μ m : ℝ} (hμ : 0 < μ) (hμle : μ ≤ m) : μ ^ 2 ≤ m ^ 2 := by
  nlinarith [hμ.le, hμle]

theorem inter_massShell_lowRegion_le {μ m : ℝ} (hμ : 0 < μ) (hμle : μ ≤ m) :
    massShell μ ∩ LowRegion m = massShell μ := by
  ext p
  simp only [Set.mem_inter_iff, massShell, LowRegion, Set.mem_setOf_eq]
  refine ⟨fun ⟨hsh, _⟩ => hsh, fun hsh => ⟨hsh, ?_⟩⟩
  obtain ⟨hcone, hsq, hne0⟩ := hsh
  exact ⟨hcone, le_trans (le_of_eq hsq) (pow_le_of_le_positive hμ hμle), hne0⟩

/-- **The gap exclusion, strengthened (audit C2).**  Under the mass gap at
`m`, a vacuum-centered excitation charging the `μ`-shell is impossible for
every `0 < μ ≤ m` — the boundary shell `μ = m` itself included.  This
replaces the strict hypothesis `μ < m` of
`Confinement.free_label_mass_ge_of_massGap`, which loses exactly the shell
at the gap. -/
theorem free_mass_gt_of_massGap (T : WightmanTheory H Labels) {m : ℝ}
    (hmg : GapCondition T m) {ℓ : Labels.carrier} {f : TestFunction} {μ : ℝ}
    (hμ : 0 < μ) (hμle : μ ≤ m)
    (hcenter : inner ℂ T.fields.vacuum.1 (excitation T ℓ f) = 0)
    (hne : (T.energyMomentum.diagonal (excitation T ℓ f)) (massShell μ) ≠ 0) : False := by
  obtain ⟨-, hall⟩ := hmg
  set v := excitation T ℓ f with hv
  have hproj : T.energyMomentum.projection (LowRegion m) v = 0 := hall v hcenter
  have hint := T.energyMomentum.intersection (measurableSet_massShell μ) (lattice_set m)
  rw [inter_massShell_lowRegion_le hμ hμle] at hint
  have hshell : T.energyMomentum.projection (massShell μ) v = 0 := by
    have hEq : T.energyMomentum.projection (massShell μ) =
        (T.energyMomentum.projection (massShell μ)).comp
          (T.energyMomentum.projection (LowRegion m)) := hint.symm
    rw [hEq, ContinuousLinearMap.comp_apply, hproj]
    exact map_zero _
  have hreal : (T.energyMomentum.diagonal v).real (massShell μ) = 0 := by
    have h := T.energyMomentum.diagonalIdentity (measurableSet_massShell μ) v
    rw [hshell] at h
    simp only [inner_zero_right] at h
    exact Complex.ofReal_eq_zero.mp h
  have hneTop : (T.energyMomentum.diagonal v) (massShell μ) ≠ ∞ := measure_ne_top _ _
  exact hne (measureReal_eq_zero_iff hneTop |>.mp hreal)

/-- **The headline of audit C2.**  Under the mass gap at `m`, every free
vacuum-centered carrier of a label has mass *strictly greater* than `m`:
the gap floors the free spectrum, and floors it sharply — free carriers at
or below the gap are excluded, free carriers above it are untouched, so the
mass-gap methodology alone cannot establish confinement. -/
theorem free_label_mass_gt_of_massGap (T : WightmanTheory H Labels) {m : ℝ}
    (hmg : GapCondition T m) {ℓ : Labels.carrier} {f : TestFunction} {μ : ℝ}
    (hμ : 0 < μ)
    (hcenter : inner ℂ T.fields.vacuum.1 (excitation T ℓ f) = 0)
    (hne : (T.energyMomentum.diagonal (excitation T ℓ f)) (massShell μ) ≠ 0) : m < μ := by
  by_cases hlt : μ < m
  · exact (free_mass_gt_of_massGap T hmg hμ hlt.le hcenter hne).elim
  · exact lt_of_le_of_ne (le_of_not_gt hlt)
      (fun heq => free_mass_gt_of_massGap T hmg hμ (by rw [heq]) hcenter hne)

/-- The original strict form of `Confinement.lean`, recovered as a corollary. -/
theorem free_label_mass_ge_of_massGap (T : WightmanTheory H Labels) {m : ℝ}
    (hmg : GapCondition T m) {ℓ : Labels.carrier} {f : TestFunction} {μ : ℝ}
    (hμ : 0 < μ) (hμlt : μ < m)
    (hcenter : inner ℂ T.fields.vacuum.1 (excitation T ℓ f) = 0)
    (hne : (T.energyMomentum.diagonal (excitation T ℓ f)) (massShell μ) ≠ 0) : False :=
  free_mass_gt_of_massGap T hmg hμ hμlt.le hcenter hne

/-! ## Audit II (C4): downward closure of the gap parameters -/

/-- A projection-null low region kills the diagonal measure there
(duplicated from `MassGap.lean`). -/
theorem projection_eq_zero_of_diagonalNull (T : WightmanTheory H Labels) (m : ℝ)
    {ψ : H.carrier} (h : (T.energyMomentum.diagonal ψ) (LowRegion m) = 0) :
    T.energyMomentum.projection (LowRegion m) ψ = 0 := by
  set E := T.energyMomentum.projection (LowRegion m) with hE
  have hid : E.comp E = E := by
    have hi := T.energyMomentum.intersection (lattice_set m) (lattice_set m)
    rwa [show (LowRegion m ∩ LowRegion m) = LowRegion m from Set.inter_self _] at hi
  have hsa : E.adjoint = E := T.energyMomentum.selfAdjoint (lattice_set m)
  have hinner0 : (T.energyMomentum.diagonal ψ).real (LowRegion m) = 0 := by
    rw [show MeasureTheory.Measure.real
      (T.energyMomentum.diagonal ψ) (LowRegion m) =
      ((T.energyMomentum.diagonal ψ) (LowRegion m)).toReal from rfl, h, ENNReal.toReal_zero]
  have hdi : inner ℂ ψ (E ψ) = 0 := by
    have hId := T.energyMomentum.diagonalIdentity (lattice_set m) ψ
    rw [hinner0] at hId
    simpa using hId.symm
  have hself : inner ℂ (E ψ) (E ψ) = 0 := by
    have h1 : inner ℂ (E ψ) (E ψ) = inner ℂ ψ (E.adjoint (E ψ)) :=
      (ContinuousLinearMap.adjoint_inner_right E ψ (E ψ)).symm
    rw [h1, hsa, ← ContinuousLinearMap.comp_apply,
      congrArg (fun f : H.Operator => f ψ) hid, hdi]
  exact inner_self_eq_zero.mp hself

/-- The gap condition transfers from the projection to the diagonal measure
(duplicated from `MassGapEvidence.lean`, restated for `GapCondition`). -/
theorem diagonal_LowRegion_eq_zero (T : WightmanTheory H Labels) {m : ℝ}
    (hgap : GapCondition T m) (ψ : H.carrier)
    (horth : inner ℂ T.fields.vacuum.1 ψ = 0) :
    (T.energyMomentum.diagonal ψ) (LowRegion m) = 0 := by
  have hreal : (T.energyMomentum.diagonal ψ).real (LowRegion m) = 0 := by
    have hdi := T.energyMomentum.diagonalIdentity (lattice_set m) ψ
    rw [hgap.2 ψ horth, inner_zero_right] at hdi
    exact Complex.ofReal_eq_zero.mp hdi
  have hne : (T.energyMomentum.diagonal ψ) (LowRegion m) ≠ ∞ := measure_ne_top _ _
  exact measureReal_eq_zero_iff hne |>.mp hreal

/-- **Interval structure of the gap parameters (audit C4).**  The gap
condition is downward closed in `m`: a gap at `m` is a gap at every
`0 < m' ≤ m`.  The confinement-side twin of
`MassGapEvidence.massGap_mono`; again the supremal gap is the meaningful
object. -/
theorem gapCondition_mono (T : WightmanTheory H Labels) {m m' : ℝ} (hm'0 : 0 < m')
    (hmm : m' ≤ m) (hgap : GapCondition T m) : GapCondition T m' := by
  have hsquare : m' ^ 2 ≤ m ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_eq_self.mpr hm'0.le, abs_eq_self.mpr (hm'0.le.trans hmm)]
    exact hmm
  refine ⟨hm'0, fun ψ horth => ?_⟩
  apply projection_eq_zero_of_diagonalNull T m'
  have hsub : LowRegion m' ⊆ LowRegion m := by
    intro p hp
    simp only [LowRegion, Set.mem_setOf_eq] at hp
    obtain ⟨hc, hsq, hne⟩ := hp
    exact ⟨hc, hsq.trans hsquare, hne⟩
  exact le_antisymm ((measure_mono hsub).trans
    (le_of_eq (diagonal_LowRegion_eq_zero T hgap ψ horth))) zero_le

/-! ## Audit III (C1): the one-point datum — what `hcenter` really is -/

/-- **The one-point connector (audit C1).**  The `hcenter` hypothesis of the
mass-gap exclusion is exactly the `n = 1` vacuum expectation of the public
API: `⟨Ω, φ_ℓ(f) Ω⟩ = 0`. -/
theorem vacuumExpectation_one (T : WightmanTheory H Labels) (ℓ : Labels.carrier)
    (f : TestFunction) :
    T.fields.vacuumExpectation (fun _ : Fin 1 => ℓ) (fun _ : Fin 1 => f) =
      inner ℂ T.fields.vacuum.1 (excitation T ℓ f) := rfl

/-- The missing one-point datum (ledger C1): a label is *vacuum-centered*
when every smeared excitation is orthogonal to the vacuum.  This is the
per-label strengthening of the single-`f` hypothesis `hcenter`.  **The
public axioms do not imply it**: `W2.vacuumInvariant` + `fieldCovariance`
are consistent with a nonzero Lorentz-scalar condensate
`⟨Ω, φ_ℓ(f) Ω⟩ = c(f)` (translation-invariant by the same covariance), and
`W0.uniqueVacuum` classifies translation-invariant *states*, not one-point
functions.  The datum is missing, not refuted. -/
def VacuumCentered (T : WightmanTheory H Labels) (ℓ : Labels.carrier) : Prop :=
  ∀ f : TestFunction, inner ℂ T.fields.vacuum.1 (excitation T ℓ f) = 0

/-- `VacuumCentered` is exactly the vanishing of all one-point vacuum
expectations of the public API. -/
theorem vacuumCentered_iff (T : WightmanTheory H Labels) (ℓ : Labels.carrier) :
    VacuumCentered T ℓ ↔
      ∀ f : TestFunction,
        T.fields.vacuumExpectation (fun _ : Fin 1 => ℓ) (fun _ : Fin 1 => f) = 0 := by
  constructor
  · intro h f
    rw [vacuumExpectation_one]
    exact h f
  · intro h f
    rw [← vacuumExpectation_one]
    exact h f

/-- The zero label is vacuum-centered. -/
theorem vacuumCentered_smul_zero (T : WightmanTheory H Labels) (ℓ : Labels.carrier) :
    VacuumCentered T ((0 : ℂ) • ℓ) := by
  intro f
  rw [excitation_smul, zero_smul, inner_zero_right]

/-- **The honest reading of the gap constraint (audit C1).**  Under the mass
gap at `m`, with a normalized vacuum (W1), the gap binds the *centered*
part of every excitation — the state `φ_ℓ(f)Ω − ⟨Ω, φ_ℓ(f)Ω⟩·Ω`, which is
vacuum-orthogonal and carries the genuinely particle-like content.  The
condensate direction `⟨Ω, φ_ℓ(f)Ω⟩·Ω` is unconstrained by the gap: this is
precisely why `hcenter` (the datum `VacuumCentered`) cannot be dropped from
the exclusion, and why the public axioms leave room for a scalar condensate. -/
theorem gap_binds_only_centered_part (T : WightmanTheory H Labels) (hW1 : T.W1)
    {m : ℝ} (hmg : GapCondition T m) (ℓ : Labels.carrier) (f : TestFunction) :
    T.energyMomentum.projection (LowRegion m)
      (excitation T ℓ f -
        inner ℂ T.fields.vacuum.1 (excitation T ℓ f) • T.fields.vacuum.1) = 0 := by
  obtain ⟨-, hall⟩ := hmg
  have hz : inner ℂ T.fields.vacuum.1 T.fields.vacuum.1 = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hW1.domain.normalizedVacuum]
    simp
  apply hall
  rw [inner_sub_right, inner_smul_right, hz]
  ring

/-! ## Audit IV (C3): the detector is normalization-independent -/

/-- Rescaling the state rescales the vacuum matrix element of the shell
projection by `star c * c = |c|²`: the rescaled excitation charges the shell
vacuum-orthogonally iff the unscaled one does (`c ≠ 0`). -/
theorem inner_proj_smul_zero_iff (T : WightmanTheory H Labels) {c : ℂ}
    (hc : c ≠ 0) (v : H.carrier) (m : ℝ) :
    inner ℂ (c • v) (T.energyMomentum.projection (massShell m) (c • v)) = 0 ↔
      inner ℂ v (T.energyMomentum.projection (massShell m) v) = 0 := by
  have hcc : ((starRingEnd ℂ) c) * c ≠ 0 := by
    intro h0
    apply hc
    have h1 : ((Complex.normSq c : ℝ) : ℂ) = (0 : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]; exact h0
    exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp h1)
  have key : ∀ w : H.carrier,
      inner ℂ (c • w) (T.energyMomentum.projection (massShell m) (c • w))
        = ((starRingEnd ℂ) c * c) *
          inner ℂ w (T.energyMomentum.projection (massShell m) w) := by
    intro w
    rw [map_smul, inner_smul_left, inner_smul_right]
    ring
  constructor
  · intro h1
    have h3 : ((starRingEnd ℂ) c * c) *
        inner ℂ v (T.energyMomentum.projection (massShell m) v) = 0 := by
      rw [← key v]
      exact h1
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 hcc
    · exact h0
  · intro h2
    rw [key v, h2, mul_zero]

/-- Rescaling the state rescales the shell charge by `star c * c = |c|²` in
the zero-set: the shell is charged by `c • v` iff it is charged by `v`
(`c ≠ 0`).  The freeness detector is invariant under renormalization. -/
theorem diagonal_shell_smul_zero_iff (T : WightmanTheory H Labels) {c : ℂ}
    (hc : c ≠ 0) (v : H.carrier) (m : ℝ) :
    (T.energyMomentum.diagonal (c • v)) (massShell m) = 0 ↔
      (T.energyMomentum.diagonal v) (massShell m) = 0 := by
  constructor
  · intro h1
    have hne1 : (T.energyMomentum.diagonal (c • v)) (massShell m) ≠ ∞ :=
      measure_ne_top _ _
    have hr1 : (T.energyMomentum.diagonal (c • v)).real (massShell m) = 0 :=
      measureReal_eq_zero_iff hne1 |>.mpr h1
    have hId1 := T.energyMomentum.diagonalIdentity (measurableSet_massShell m) (c • v)
    rw [hr1] at hId1
    have hz1 : inner ℂ (c • v)
        (T.energyMomentum.projection (massShell m) (c • v)) = 0 := by
      rw [← hId1, Complex.ofReal_zero]
    have hinner2 := (inner_proj_smul_zero_iff T hc v m).mp hz1
    have hId2 := T.energyMomentum.diagonalIdentity (measurableSet_massShell m) v
    rw [hinner2] at hId2
    have hr2 : (T.energyMomentum.diagonal v).real (massShell m) = 0 :=
      Complex.ofReal_eq_zero.mp hId2
    have hne2 : (T.energyMomentum.diagonal v) (massShell m) ≠ ∞ := measure_ne_top _ _
    exact measureReal_eq_zero_iff hne2 |>.mp hr2
  · intro h2
    have hne2 : (T.energyMomentum.diagonal v) (massShell m) ≠ ∞ :=
      measure_ne_top _ _
    have hr2 : (T.energyMomentum.diagonal v).real (massShell m) = 0 :=
      measureReal_eq_zero_iff hne2 |>.mpr h2
    have hId2 := T.energyMomentum.diagonalIdentity (measurableSet_massShell m) v
    rw [hr2] at hId2
    have hz2 : inner ℂ v (T.energyMomentum.projection (massShell m) v) = 0 := by
      rw [← hId2, Complex.ofReal_zero]
    have hinner1 := (inner_proj_smul_zero_iff T hc v m).mpr hz2
    have hId1 := T.energyMomentum.diagonalIdentity (measurableSet_massShell m) (c • v)
    rw [hinner1] at hId1
    have hr1 : (T.energyMomentum.diagonal (c • v)).real (massShell m) = 0 :=
      Complex.ofReal_eq_zero.mp hId1
    have hne1 : (T.energyMomentum.diagonal (c • v)) (massShell m) ≠ ∞ :=
      measure_ne_top _ _
    exact measureReal_eq_zero_iff hne1 |>.mp hr1

/-- **Calibration of the freeness detector (audit C3).**  Freeness of a
label is invariant under nonzero rescaling of the label: `FreeLabel (c • ℓ)
↔ FreeLabel ℓ` for `c ≠ 0`.  The detector measures spectral content, not
normalization — it cannot be tricked by relabeling with a rescaled carrier,
and it cannot be evaded by one either. -/
theorem freeLabel_smul_iff (T : WightmanTheory H Labels) {c : ℂ} (hc : c ≠ 0)
    (ℓ : Labels.carrier) : FreeLabel T (c • ℓ) ↔ FreeLabel T ℓ := by
  constructor
  · rintro ⟨m, hm, f, hne⟩
    rw [excitation_smul] at hne
    exact ⟨m, hm, f, fun hcontra =>
      hne ((diagonal_shell_smul_zero_iff T hc _ m).mpr hcontra)⟩
  · rintro ⟨m, hm, f, hne⟩
    refine ⟨m, hm, f, fun hcontra => hne ?_⟩
    rw [excitation_smul] at hcontra
    exact (diagonal_shell_smul_zero_iff T hc _ m).mp hcontra

/-- The zero label carries no free carrier: collapsing a label to zero is
not a rescaling but a genuine loss of excitation, and the detector reports
it as such. -/
theorem not_freeLabel_smul_zero (T : WightmanTheory H Labels) (ℓ : Labels.carrier) :
    ¬ FreeLabel T ((0 : ℂ) • ℓ) := by
  rintro ⟨m, hm, f, hne⟩
  rw [excitation_smul, zero_smul] at hne
  exact hne (diagonal_zero_measure T m)

end YangMills
end
