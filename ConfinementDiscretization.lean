import ChallengeSpec

/-!
# Discretizing infinite space to capture quark confinement

Round 12 of the completion protocol. The task: *discretize infinite space to
capture quark confinement*, evaluate the entire confinement methodology
including the possibility of refuting it, and state what is definitively
substantiable — consulting the three approaches of
*Three Approaches to Constructing the Lorentz Unitary Operators*
(reconstruction; generators; lattice→continuum) simultaneously.

The machine-checked content, in the family's discipline (standalone module
importing only `ChallengeSpec`, no `sorry`, no `axiom`, no warnings):

* **The spatial box family is a lossless countable discretization of infinite
  space.** `univ_eq_iUnion_spatialBox`: the boxes `{p | ‖spatial p‖ ≤ n}`
  exhaust space; `measure_univ_eq_iSup_boxes`: the joint energy-momentum
  measure of a state is exactly the supremum of its box weights — no spectral
  weight escapes the countable family; `total_real`: the total weight is the
  state's own norm squared (`re ⟪ψ,ψ⟫ = ‖ψ‖²`).
* **The escape functional vanishes, for every state, with no hypotheses**
  (`escaped_capture`): for every `ε > 0` there is a finite box containing all
  but `ε` of the spectral weight. This is the lattice→continuum "convergence"
  step of the third approach, discharged at the measure level.
* **The refutation of the naive method** (`NaiveBoxCaptured`,
  `naiveCapture_of_free`): the box-escape criterion just described is
  satisfied by *every* finite-measure state — in particular by the excitation
  of a spectrally *free*, i.e. unconfined, label. Naive spatial discretization
  therefore cannot define, detect, or refute confinement: the criterion is
  vacuous. This is the module's elimination result, and it shows *why* the
  discretization step alone cannot close the confinement node.
* **What discretization *does* capture exactly**
  (`boxNull_iff_massShellNull`, `confined_iff_boxNull`): the
  confinement-relevant observable — the positive-mass-shell weight of a
  label's excitation — satisfies
  `μ (massShell m) = 0 ↔ ∀ n, μ (massShell m ∩ box n) = 0`, and hence
  `ConfinedLabel T ℓ ↔ ∀ m > 0, ∀ f, ∀ n, μ (massShell m ∩ box n) = 0`.
  Infinite-space confinement is *exactly* the countable box test: to certify
  that a label carries no free on-shell carrier it suffices to check every
  finite box, and nothing short of all of them will do.

Mapping of the three approaches of the reference document: route 3
(lattice→continuum) is the one this module formalizes — its convergence step
is `measure_univ_eq_iSup_boxes`/`escaped_capture` (proved, unconditional) and
its intertwining step is precisely the gauge-interface datum
(`GaugeIntertwinesTypeDef` + `ShellNeutral` of `Confinement.lean`), which no
discretization supplies — the vacuity theorem is the formal reason. Route 1
(reconstruction) fails for the documented reason that the public axioms carry
no Lorentz/gauge intertwining beyond `translationCompatibility`; route 2
(generators) has no object to act on (`GaugeGroup` is an orphan structure).
The definitive substantiable conclusion: the discretization of infinite space
is lossless (necessary and exact) but blind — the confinement content lives
entirely in the mass-shell observable and the interface datum, exactly where
the corpus's direct-sum witness (`ConfinementScenarios.md` Part IV) already
located it.
-/
set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Set Function Filter
open scoped Topology NNReal ENNReal

variable {H : HilbertSpace} {Labels : FieldLabels}

/-! ## Geometry copied from the public coordinates (via `Confinement.lean`) -/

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

/-! ## The positive-mass shell and the spectral confinement predicate -/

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

/-- One smeared field application to the vacuum: the state `φ_ℓ(f)Ω`. -/
def excitation (T : WightmanTheory H Labels) (ℓ : Labels.carrier)
    (f : TestFunction) : H.carrier := (T.fields.field ℓ f T.fields.vacuum).1

/-- A label is **spectrally free** if some of its vacuum excitations charge a
positive-mass shell of the joint energy-momentum PVM. -/
def FreeLabel (T : WightmanTheory H Labels) (ℓ : Labels.carrier) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ f : TestFunction,
    (T.energyMomentum.diagonal (excitation T ℓ f)) (massShell m) ≠ 0

/-- Spectral confinement of a label: no free on-shell carrier at all. -/
def ConfinedLabel (T : WightmanTheory H Labels) (ℓ : Labels.carrier) : Prop :=
  ¬ FreeLabel T ℓ

/-! ## The spatial box family: a countable discretization of infinite space -/

/-- The box of spatial radius `R`: the region of space visible at distance
scale `R`. The discretization of infinite space is the countable family
`spatialBox n`, `n : ℕ`. -/
def spatialBox (R : ℝ) : Set Spacetime := {p : Spacetime | ‖spatial p‖ ≤ R}

theorem measurableSet_spatialBox (R : ℝ) : MeasurableSet (spatialBox R) :=
  (isClosed_le spatial_norm_cont continuous_const).measurableSet

theorem spatialBox_mono {R R' : ℝ} (h : R ≤ R') : spatialBox R ⊆ spatialBox R' :=
  fun _p hp => le_trans hp h

/-- The countable box family exhausts infinite space: every point of space
lies in some finite box. -/
theorem univ_eq_iUnion_spatialBox : (Set.univ : Set Spacetime) = ⋃ n : ℕ, spatialBox ((n : ℝ)) := by
  ext p
  constructor
  · intro _
    obtain ⟨k, hk⟩ := exists_nat_gt ‖spatial p‖
    exact Set.mem_iUnion.mpr ⟨k, le_of_lt hk⟩
  · intro _
    trivial

/-- **Lossless capture, part 1.** The joint energy-momentum measure of a
state on all of space is exactly the supremum of its box weights: the
countable discretization of infinite space loses no spectral weight. -/
theorem measure_univ_eq_iSup_boxes (T : WightmanTheory H Labels) (ψ : H.carrier) :
    (T.energyMomentum.diagonal ψ) (Set.univ : Set Spacetime)
      = ⨆ n : ℕ, (T.energyMomentum.diagonal ψ) (spatialBox ((n : ℝ))) := by
  have hmono : Monotone (fun n : ℕ => spatialBox ((n : ℝ))) :=
    fun a b hab => spatialBox_mono (Nat.cast_le.mpr hab)
  have h := (hmono).measure_iUnion (μ := T.energyMomentum.diagonal ψ)
  rw [univ_eq_iUnion_spatialBox]
  exact h

/-- **Lossless capture, part 2.** The total spectral weight of a state is its
own norm squared: `re ⟪ψ, ψ⟫ = ‖ψ‖²`. The boxes' supremum therefore
reconstructs the state's norm — the discretization is exact. -/
theorem total_real (T : WightmanTheory H Labels) (ψ : H.carrier) :
    ↑((T.energyMomentum.diagonal ψ).real (Set.univ : Set Spacetime))
      = inner ℂ ψ ψ := by
  have h := T.energyMomentum.diagonalIdentity
    (show MeasurableSet (Set.univ : Set Spacetime) from MeasurableSet.univ) ψ
  have h' : inner ℂ ψ (T.energyMomentum.projection Set.univ ψ) = inner ℂ ψ ψ := by
    rw [T.energyMomentum.univ, ContinuousLinearMap.id_apply]
  rw [h'] at h
  exact h

/-- The norm form of the total weight. -/
theorem total_real_norm (ψ : H.carrier) :
    RCLike.re (inner ℂ ψ ψ) = ‖ψ‖ ^ 2 :=
  inner_self_eq_norm_sq ψ

/-! ## The escape functional and its unconditional vanishing -/

/-- The region escaped by scale `n`: the part of space beyond the box
`spatialBox n`. -/
def escapeSet (n : ℕ) : Set Spacetime := {p : Spacetime | ((n : ℝ)) < ‖spatial p‖}

theorem escapeSet_compl (n : ℕ) : escapeSet n = (spatialBox ((n : ℝ)))ᶜ := by
  ext p
  simp only [escapeSet, spatialBox, Set.mem_compl_iff, Set.mem_setOf_eq, not_le]

theorem measurableSet_escapeSet (n : ℕ) : MeasurableSet (escapeSet n) := by
  rw [escapeSet_compl]
  exact (measurableSet_spatialBox ((n : ℝ))).compl

theorem escapeSet_antitone : Antitone (fun n : ℕ => escapeSet n) :=
  fun _a b hab p hp =>
    lt_of_le_of_lt (Nat.cast_le.mpr hab) (show (b : ℝ) < ‖spatial p‖ from hp)

/-- The escaped regions shrink to nothing: no point of space has infinite
spatial norm. -/
theorem iInter_escapeSet_empty : (⋂ n : ℕ, escapeSet n) = ∅ := by
  ext p
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨k, hk⟩ := exists_nat_gt ‖spatial p‖
  have hk' : (k : ℝ) < ‖spatial p‖ := hp k
  exact absurd hk (not_lt.mpr hk'.le)

/-- **The escape infimum vanishes, for every state, with no hypotheses.**
The joint energy-momentum measure is finite, so continuity from above gives
`⨅ n, μ (escape n) = μ ∅ = 0`. -/
theorem escaped_iInf (T : WightmanTheory H Labels) (ψ : H.carrier) :
    ⨅ n : ℕ, (T.energyMomentum.diagonal ψ) (escapeSet n) = 0 := by
  have hmeas : ∀ n : ℕ, NullMeasurableSet (escapeSet n)
      (T.energyMomentum.diagonal ψ) := fun n =>
    (measurableSet_escapeSet n).nullMeasurableSet
  have hfin : ∃ n : ℕ, (T.energyMomentum.diagonal ψ) (escapeSet n) ≠ ∞ :=
    ⟨0, ne_of_lt (measure_lt_top _ _)⟩
  have h := Antitone.measure_iInter (μ := T.energyMomentum.diagonal ψ)
    escapeSet_antitone hmeas hfin
  rw [iInter_escapeSet_empty, measure_empty] at h
  exact h.symm

/-- **The capture theorem (unconditional).** For every state and every
`ε > 0` there is a finite box containing all but `ε` of the state's
spectral weight. This is the lattice→continuum convergence step, discharged:
the countable discretization of infinite space sees everything up to an
arbitrarily small residue. -/
theorem escaped_capture (T : WightmanTheory H Labels) (ψ : H.carrier)
    (ε : ENNReal) (hε : 0 < ε) :
    ∃ n : ℕ, (T.energyMomentum.diagonal ψ) (escapeSet n) ≤ ε := by
  by_contra hcon
  have hnot : ∀ n : ℕ, ¬ ((T.energyMomentum.diagonal ψ) (escapeSet n) ≤ ε) :=
    fun n hn => hcon ⟨n, hn⟩
  have hall : ∀ n : ℕ, ε ≤ (T.energyMomentum.diagonal ψ) (escapeSet n) :=
    fun n => le_of_lt (not_le.mp (hnot n))
  have hle : ε ≤ ⨅ n : ℕ, (T.energyMomentum.diagonal ψ) (escapeSet n) :=
    le_iInf_iff.mpr hall
  rw [escaped_iInf] at hle
  exact hε.ne' (le_antisymm hle zero_le)

/-! ## The refutation: the naive box criterion is vacuous -/

/-- The **naive discretized confinement criterion**: "the charge stays in
some finite box" — for every `ε > 0` some finite box holds all but `ε` of the
spectral weight. This is the predicate a naive spatial discretization of
infinite space would propose as the definition of confinement. -/
def NaiveBoxCaptured (T : WightmanTheory H Labels) (ψ : H.carrier) : Prop :=
  ∀ ε : ENNReal, 0 < ε → ∃ n : ℕ, (T.energyMomentum.diagonal ψ) (escapeSet n) ≤ ε

/-- **The refutation.** The naive criterion holds for *every* state of every
theory, with no hypotheses at all: it is a property of finite measures, not
of confinement. -/
theorem naiveCapture_universal (T : WightmanTheory H Labels) (ψ : H.carrier) :
    NaiveBoxCaptured T ψ :=
  fun ε hε => escaped_capture T ψ ε hε

/-- **The vacuity corollary.** A spectrally *free* — i.e. unconfined — label
satisfies the naive box criterion: the excitation carrying a free on-shell
particle is just as box-capturable as any other state. Naive spatial
discretization cannot define, detect, or refute confinement. -/
theorem naiveCapture_of_free (T : WightmanTheory H Labels) {ℓ : Labels.carrier}
    (hfree : FreeLabel T ℓ) :
    ∃ f : TestFunction, NaiveBoxCaptured T (excitation T ℓ f) := by
  obtain ⟨m, hm, f, hne⟩ := hfree
  exact ⟨f, fun ε hε => escaped_capture T _ ε hε⟩

/-! ## What the discretization does capture: the mass-shell test, box by box -/

/-- The mass-shell weight inside box `n`: the confinement-relevant observable
of the discretized theory. -/
def massShellBox (m : ℝ) (n : ℕ) : Set Spacetime :=
  massShell m ∩ spatialBox ((n : ℝ))

theorem measurableSet_massShellBox (m : ℝ) (n : ℕ) :
    MeasurableSet (massShellBox m n) :=
  (measurableSet_massShell m).inter (measurableSet_spatialBox ((n : ℝ)))

theorem massShellBox_mono (m : ℝ) : Monotone (fun n : ℕ => massShellBox m n) :=
  fun _ _ hab _ hs => ⟨hs.1, spatialBox_mono (Nat.cast_le.mpr hab) hs.2⟩

/-- The mass shell is the union of its box restrictions: the countable box
family sees all of it. -/
theorem massShellBox_iUnion (m : ℝ) : (⋃ n : ℕ, massShellBox m n) = massShell m := by
  ext p
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
    exact hn.1
  · intro hp
    obtain ⟨k, hk⟩ := exists_nat_gt ‖spatial p‖
    refine Set.mem_iUnion.mpr ⟨k, hp, ?_⟩
    show ‖spatial p‖ ≤ (k : ℝ)
    exact le_of_lt hk

/-- **The exact discretization of the confinement observable.** The
mass-shell weight is the supremum of its box weights: nothing on the mass
shell escapes the boxes, and the boxes see nothing but the mass shell. -/
theorem measure_massShell_eq_iSup_boxes (T : WightmanTheory H Labels) (ψ : H.carrier)
    (m : ℝ) :
    (T.energyMomentum.diagonal ψ) (massShell m)
      = ⨆ n : ℕ, (T.energyMomentum.diagonal ψ) (massShellBox m n) := by
  have h := (massShellBox_mono m).measure_iUnion (μ := T.energyMomentum.diagonal ψ)
  rw [massShellBox_iUnion] at h
  exact h

/-- **The box test is exact.** The mass-shell weight vanishes if and only if
it vanishes in every finite box: infinite-space confinement information is
*exactly* the countable box family's information — no finite subfamily
suffices, and the full family is not too much. -/
theorem boxNull_iff_massShellNull (T : WightmanTheory H Labels) (ψ : H.carrier)
    (m : ℝ) :
    (T.energyMomentum.diagonal ψ) (massShell m) = 0
      ↔ ∀ n : ℕ, (T.energyMomentum.diagonal ψ) (massShellBox m n) = 0 := by
  constructor
  · intro h n
    have hle : (T.energyMomentum.diagonal ψ) (massShellBox m n)
        ≤ (T.energyMomentum.diagonal ψ) (massShell m) :=
      measure_mono Set.inter_subset_left
    rw [h] at hle
    exact le_antisymm hle zero_le
  · intro hall
    rw [measure_massShell_eq_iSup_boxes]
    exact le_antisymm (iSup_le fun n => le_of_eq (hall n)) zero_le

/-- **The main theorem: discretized confinement, exactly.** A label is
confined (no free on-shell carrier in infinite space) if and only if its
excitations' mass-shell weights vanish in every finite box at every positive
mass scale. The infinite-space condition and the countable box condition are
one condition. -/
theorem confined_iff_boxNull (T : WightmanTheory H Labels) (ℓ : Labels.carrier) :
    ConfinedLabel T ℓ
      ↔ ∀ (m : ℝ), 0 < m → ∀ (f : TestFunction) (n : ℕ),
          (T.energyMomentum.diagonal (excitation T ℓ f)) (massShellBox m n) = 0 := by
  constructor
  · intro hconf m hm f n
    by_contra hne
    exfalso
    apply hconf
    refine ⟨m, hm, f, ?_⟩
    intro hms
    have hle : (T.energyMomentum.diagonal (excitation T ℓ f)) (massShellBox m n)
        ≤ (T.energyMomentum.diagonal (excitation T ℓ f)) (massShell m) :=
      measure_mono Set.inter_subset_left
    rw [hms] at hle
    exact hne (le_antisymm hle zero_le)
  · intro hbox hfree
    obtain ⟨m, hm, f, hne⟩ := hfree
    have hn : ∀ n : ℕ, (T.energyMomentum.diagonal (excitation T ℓ f)) (massShellBox m n) = 0 :=
      hbox m hm f
    exact hne ((boxNull_iff_massShellNull T (excitation T ℓ f) m).mpr hn)


/-! ## Audit I (thirteenth pass): the finite subfamily question

The preceding layer proved that the *countably infinite* box family
characterizes mass-shell nullity exactly (`boxNull_iff_massShellNull`) but
left the claim "no finite subfamily suffices" semantic. This audit makes it
formal, and adversarial:

* the box characterization is a theorem of pure measure theory: it holds for
  *every* measure on spacetime, finite or not, spectral or not
  (`measure_massShell_eq_iSup_boxes_gen`, `boxNull_iff_massShellNull_gen`);
* any finite test collapses to a single box (`finite_test_eq_single`) —
  "checking finitely many boxes" *is* "checking one bigger box";
* finite tests are not merely insufficient but **foolable**: for every
  cutoff `N` and every mass `m > 0` there is a *probability* measure
  vanishing on every box `n ≤ N` whose mass-shell weight is `1` — the
  spectral ghost of a free particle of momentum `N + 1`, carried by the
  explicit boosted on-shell point `boostedPoint m s` (`time = √(m² + s²)`,
  `‖spatial‖ = s`), which lies on the mass shell of `m` for *every* `s > 0`
  (`boosted_mem_massShell`, `massShell_meets_compl_box`). The fool is a
  finite measure, so finiteness does not rescue finite testing; what the
  countable family buys is exactly its countable extent — the shell is
  unbounded in space and only the union of all boxes sees it.
-/

/-- The boosted on-shell point of mass `m` and spatial momentum `s`: energy
`√(m² + s²)`, spatial part `s` along axis `0`. It lies on the mass shell of
`m` for every `s > 0` — the mass shell is unbounded in space. -/
def boostedPoint (m s : ℝ) : Spacetime :=
  PiLp.single 2 (timeAxis : Axis) (Real.sqrt (m ^ 2 + s ^ 2))
    + PiLp.single 2 ((0 : SpaceAxis).castSucc) s

lemma boosted_ofLp (m s : ℝ) (j : Axis) :
    WithLp.ofLp (boostedPoint m s) j =
      (if j = (timeAxis : Axis) then Real.sqrt (m ^ 2 + s ^ 2) else 0) +
      (if j = (0 : SpaceAxis).castSucc then s else 0) := by
  simp only [boostedPoint, WithLp.ofLp_add, Pi.add_apply, PiLp.single_apply]

theorem boosted_time (m s : ℝ) :
    time (boostedPoint m s) = Real.sqrt (m ^ 2 + s ^ 2) := by
  show (WithLp.ofLp (boostedPoint m s)) timeAxis = _
  rw [boosted_ofLp, if_pos (rfl : timeAxis = timeAxis),
    if_neg (Ne.symm (Fin.castSucc_ne_last (0 : SpaceAxis))), add_zero]

theorem boosted_spatial_single (m s : ℝ) :
    spatial (boostedPoint m s) = PiLp.single 2 (0 : SpaceAxis) s := by
  refine PiLp.ext fun i => ?_
  have h1 : WithLp.ofLp (spatial (boostedPoint m s)) i
      = WithLp.ofLp (boostedPoint m s) (i.castSucc : Axis) := rfl
  rw [h1, boosted_ofLp, if_neg (Fin.castSucc_ne_last i)]
  by_cases h : i = 0
  · subst h; simp
  · rw [PiLp.single_apply, if_neg h,
      if_neg (fun hh => h (Fin.castSucc_inj.mp hh))]
    ring

theorem boosted_norm (m s : ℝ) :
    ‖spatial (boostedPoint m s)‖ = |s| := by
  rw [boosted_spatial_single, PiLp.norm_single]
  exact Real.norm_eq_abs s

/-- The boosted point lies on the positive-mass shell of `m` whenever
`m > 0` and `s > 0`: shell membership is unbounded in spatial momentum. -/
theorem boosted_mem_massShell {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    boostedPoint m s ∈ massShell m := by
  have htime : time (boostedPoint m s) = Real.sqrt (m ^ 2 + s ^ 2) := boosted_time m s
  have hnorm : ‖spatial (boostedPoint m s)‖ = s := by
    rw [boosted_norm m s, abs_of_pos hs]
  refine ⟨?_, ?_, ?_⟩
  · show ‖spatial (boostedPoint m s)‖ ≤ time (boostedPoint m s)
    rw [htime, hnorm]
    exact Real.le_sqrt_of_sq_le (by have := sq_nonneg m; linarith)
  · show minkowskiSquare (boostedPoint m s) = m ^ 2
    unfold minkowskiSquare
    rw [htime, hnorm, Real.sq_sqrt (by positivity)]
    ring
  · intro h0
    have hz : time (0 : Spacetime) = 0 := by
      show (WithLp.ofLp (0 : Spacetime)) timeAxis = 0
      simp
    rw [h0, hz] at htime
    exact absurd htime.symm (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

theorem boosted_outside {m s : ℝ} (hs : 0 < s) {N n : ℝ} (hN : N < s) (hn : n ≤ N) :
    boostedPoint m s ∉ spatialBox n := fun hmem => by
  have hle : ‖spatial (boostedPoint m s)‖ ≤ n := hmem
  rw [(boosted_norm m s).trans (abs_of_pos hs)] at hle
  linarith

/-- The mass shell of `m > 0` meets the complement of every finite box:
no box contains it. -/
theorem massShell_meets_compl_box {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ∃ p ∈ massShell m, p ∉ spatialBox ((n : ℝ)) :=
  ⟨boostedPoint m ((n : ℝ) + 1), boosted_mem_massShell hm (by positivity),
    boosted_outside (by positivity) (show (n : ℝ) < (n : ℝ) + 1 by linarith)
      (le_refl _)⟩

/-- **The box characterization, generalized.** For *every* measure on
spacetime — no finiteness, no spectral origin — the mass-shell weight is the
supremum of its box weights. -/
theorem measure_massShell_eq_iSup_boxes_gen (μ : Measure Spacetime) (m : ℝ) :
    μ (massShell m) = ⨆ n : ℕ, μ (massShellBox m n) := by
  have h := (massShellBox_mono m).measure_iUnion (μ := μ)
  rw [massShellBox_iUnion] at h
  exact h

/-- **The box test is exact for every measure.** Shell nullity is box nullity
at all scales — a theorem of pure measure theory, valid without any
finiteness or spectral hypothesis. -/
theorem boxNull_iff_massShellNull_gen (μ : Measure Spacetime) (m : ℝ) :
    μ (massShell m) = 0 ↔ ∀ n : ℕ, μ (massShellBox m n) = 0 := by
  constructor
  · intro h n
    have hle : μ (massShellBox m n) ≤ μ (massShell m) :=
      measure_mono Set.inter_subset_left
    rw [h] at hle
    exact le_antisymm hle zero_le
  · intro hall
    rw [measure_massShell_eq_iSup_boxes_gen]
    exact le_antisymm (iSup_le fun n => le_of_eq (hall n)) zero_le

/-- **A finite test is a single box.** Checking the boxes `n ≤ N` is
equivalent to checking box `N` alone (the family is monotone): a finite
family of boxes carries no more information than its largest member. -/
theorem finite_test_eq_single (μ : Measure Spacetime) (m : ℝ) (N : ℕ) :
    (∀ n ≤ N, μ (massShellBox m n) = 0) ↔ μ (massShellBox m N) = 0 := by
  constructor
  · intro h; exact h N (Nat.le_refl N)
  · intro h n hn
    have hle : μ (massShellBox m n) ≤ μ (massShellBox m N) :=
      measure_mono (massShellBox_mono m (Nat.cast_le.mpr hn))
    rw [h] at hle
    exact le_antisymm hle zero_le

/-- **The fooling theorem (the audit's refutation of finite testing).** For
every cutoff `N` and every mass `m > 0` there is a *probability* measure
that vanishes on every box `n ≤ N` yet charges the mass shell of `m` with
weight `1`: the Dirac measure at the boosted on-shell point of momentum
`N + 1`. No finite family of boxes can certify or refute mass-shell
content — even against finite measures. The countable family, by
`boxNull_iff_massShellNull_gen`, can. -/
theorem finite_test_fooled (m : ℝ) (hm : 0 < m) (N : ℕ) :
    ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧
      (∀ n : ℕ, (n : ℝ) ≤ (N : ℝ) → μ (massShellBox m n) = 0) ∧
      μ (massShell m) = 1 := by
  refine ⟨Measure.dirac (boostedPoint m ((N : ℝ) + 1)), inferInstance,
    fun n hn => ?_, ?_⟩
  · have hmeas : MeasurableSet (massShellBox m n) := measurableSet_massShellBox m n
    have hq : boostedPoint m ((N : ℝ) + 1) ∉ massShellBox m n := fun hmem =>
      boosted_outside (s := (N : ℝ) + 1) (by positivity)
        (show (N : ℝ) < (N : ℝ) + 1 by linarith) hn hmem.2
    rw [Measure.dirac_apply' _ hmeas]
    exact Set.indicator_of_notMem hq _
  · rw [Measure.dirac_apply' _ (measurableSet_massShell m)]
    rw [Set.indicator_of_mem (boosted_mem_massShell hm (by positivity))]
    rfl


/-! ## Audit II (fourteenth pass): exact capture duality

The capture theorem (escaped_capture) bounds the escaped weight by ε. This
audit makes the bookkeeping exact: the escaped weight is *exactly* the
uncaptured weight, the measure-theoretic complement identity — nothing is
lost and nothing double-counted between the box and its complement. The
confinement-side transposition of the mass-gap layer's residual identity
(the shell is the exact residual of the rate-and-covering method): here the
residue of the box method at stage `n` is exactly the weight outside box
`n`, and its infimum over the countable family is 0 (escaped_iInf) — the
discretization has no residual of its own; the confinement residue lives
entirely in the interface datum.
-/

/-- **Exact capture duality.** For every state, the escaped weight at
stage `n` equals the total weight minus the box weight. -/
theorem measure_escape_eq_total_sub_box (T : WightmanTheory H Labels) (ψ : H.carrier)
    (n : ℕ) :
    (T.energyMomentum.diagonal ψ) (escapeSet n)
      = (T.energyMomentum.diagonal ψ) Set.univ
        - (T.energyMomentum.diagonal ψ) (spatialBox ((n : ℝ))) := by
  rw [escapeSet_compl n]
  exact measure_compl (measurableSet_spatialBox ((n : ℝ))) (measure_ne_top _ _)

end YangMills
end
