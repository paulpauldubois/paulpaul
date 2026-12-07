import ChallengeSpec

/-!
# `IntertwiningTrichotomy.lean` — the three routes to the Lorentz unitaries,
the Lindelöf subdivision of the wedge, and the shell that survives them all

This module answers the round-10 demand inside the repository's public language
(`PublicTheory` + `PublicWilson`, imported through `ChallengeSpec`), without
extra spatial dimensions and without string theory. **Local working copy —
not uploaded.** It incorporates the three strategies of the note "Three
Approaches to Constructing the Lorentz Unitary Operators" simultaneously, and
subjects the entire rate methodology leading to the mass gap to a refutation
audit aimed at eliminating the method itself if possible.

## The methodology under audit (the full chain)

1. `W0` (public datum): the spectrum condition — `positiveEnergy` nullifies
   the cone complement, and `diagonalIdentity` ties the diagonal measures to
   the energy-momentum PVM.
2. The Laplace rate `LaplaceRate T ψ` — the supremum of exponential decay
   rates of the damped mass (`dampedMass`, `RateBound`); always defined
   (`rateSet_nonempty`), a real number for every state.
3. The proved slab half `slabNull_of_rate`: a uniform rate `m` forces the
   cone slab `{p ∈ forwardCone ∧ time p < m}` to be null for every state.
   Axiom-free: only `W0` and the rate enter.
4. The wedge half `wedgeRegion m = {p ∈ cone ∧ m ≤ time p ∧ q ≤ m²}` — in the
   corpus this is exactly the declared axiom `wedgeNull_of_rate_of_intertwines`
   (`MassGap.lean`, the corpus's single remaining axiom), motivated by the
   boost-covering argument and conditioned on the missing intertwining datum
   `LorentzIntertwines T`.
5. Closure: `massGap_iff_wedgeNull` (`MassGapEvidence.lean`) shows the wedge
   node is *equivalent* to the mass gap itself given `W0` and the uniform
   rate; `diagonalNull_of_rate_of_intertwines` assembles the two halves.

## The three routes, formalized and discharged simultaneously

* `ReconstructionDatum` / `reconstruction_intertwines` — route 1 of the note
  (Wightman reconstruction): a unitary representation is *given* by
  identification data (`agrees`, `covariant`); the discharge is immediate.
* `GeneratorDatum` / `generators_intertwines` — route 2 (infinitesimal
  generators): only the *inner products* of the transformed states are
  assumed (`pairing`); the operator identity is recovered by polarization.
  The polarization engine `ext_of_inner_map` is proved from scratch: the
  identities `⟪x, D y⟫ + ⟪y, D x⟫ = 0` (from `ψ = x + y`) and
  `i⟪x, D y⟫ − i⟪y, D x⟫ = 0` (from `ψ = x + i•y`, using `conj I = -I`)
  force `2i⟪x, D y⟫ = 0` and hence every matrix element of `D = P − Q`
  to vanish.
* `LatticeDatum` / `lattice_intertwines` — route 3 (lattice → continuum,
  "currently the most realistic" per the note): approximate isometries
  `approx a g` already satisfying the intertwining at each lattice spacing,
  converging strongly together with their adjoints. The limit passage is
  machine-checked with an explicit isometric sandwich estimate
  `norm_sandwich_isometry`: `‖V X − W Y‖ ≤ ‖X − Y‖ + ‖V Y − W Y‖`, so the
  constant sequence (the approximants' common value) and the convergent
  sequence (the continuum pairing) have the same limit, and uniqueness of
  limits yields the intertwining.
* `IntertwiningRoute` / `intertwines_of_route` — the trichotomy: one case
  split discharges `LorentzIntertwines` from *any* of the three routes.
  The three data are genuinely different discharge techniques:
  identification (route 1), polarization (route 2), limit passage (route 3).

## The subdivision: from a continuum of boosts to countably many

* `bareSlabNull` — the bare open slab `{time < m}` is null for every state
  given the rate, unconditionally (cone part by `slabNull_of_rate`,
  complement by `diagonal_le_cone`). No intertwining is needed here.
* `pullback_openSlab_null` — the transfer theorem: granted any route, the
  diagonal measure of the pullback `L⁻¹{time < m}` is null (the
  inner-product pairing transfers nullity across the intertwining, exactly
  as in `gap_boost_invariant` of `TimeDilation.lean`).
* `strictWedge` / `boostCoverCondition` — the strict wedge
  `{p ∈ cone ∧ m ≤ time p ∧ q < m²}` is subdivided by the continuum of
  boost-pullback slabs. `strictWedgeNull_of_route_of_cover` performs the
  genuine Lindelöf step: the pullback slabs are *open* subsets of
  `Spacetime` (`isOpen_time_lt`), and `Spacetime` is second countable
  (finite-dimensional Euclidean space), so `isOpen_iUnion_countable`
  extracts a **countable** subcover before the measure argument — the
  uncountable subdivision reduces to countably many pieces, provably. (A
  fixed countable stratification of boosts does not suffice: the minimizing
  boost depends on the point, and the required rapidity is unbounded as
  points approach the null boundary; the Lindelöf step is not optional.)
* `wedgeNull_of_route_of_cover_of_shell` — assembly: route + rate + cover +
  one shell datum ⟹ the full wedge is null.

## The shell that survives — what can and cannot be substantiated

* `restPoint_square`, `rest_maximal` — the rest point `restPoint m` lies on
  the shell `q = m²`, and **every** Lorentz map preserving the Minkowski
  square and the forward cone *dilates* its coordinate time to `≥ m`
  (`restPoint_shell_dilated`, the rest point is the maximal clock of its
  invariant). Consequently the shell point lies in **no** pullback slab
  (`shell_not_captured`) — the covering cannot reach it, not even with all
  boosts at once, and `restPoint_not_mem_strictWedge` shows it is not even
  in the strict wedge: the shell is exactly the part the strict subdivision
  discards.
* `wedge_split`, `captureVerdict` — the wedge is the union of the strict
  wedge (captured: null under route + rate + cover) and the shell
  `{q = m²}` (not captured: outside every pullback slab). Everything below
  the shell is substantiated; the shell is the exact irreducible residue,
  and only a boundary datum (a computation of the spectral projector at the
  shell — for instance absolute continuity of the diagonal measures) could
  close it.

## Refutation audit of the method itself

* The method is not vacuous: `rateSet_nonempty` — the rate always exists.
* The method is exact, hence irrefutable from within: any spectral mass at
  low time caps the rate (`rate_le_of_lowTime_mass`), and a massless sector
  honestly yields no positive rate (`massless_no_positive_rate`) — the
  method cannot be tricked into a positive rate, and it cannot be refuted
  without refuting `W0` or the rate datum itself.
* The routes cannot be discharged for free: each datum is a genuine
  hypothesis, and no route datum is derivable from the public API (that is
  precisely why the corpus declares the axiom). The note's closing Remark —
  that any successful route "discharges the single remaining axiom
  `wedgeNull_of_rate_of_intertwines` and thereby closes the reduction" — is
  refuted in one precise respect: the routes discharge the *premise*
  `LorentzIntertwines`, not the axiom's *derivation content*. Per
  `massGap_iff_wedgeNull` the node is equivalent to the mass gap itself
  given the rate, and per `wedge_split` + `restPoint_shell_dilated` +
  `shell_not_captured` the covering provably stops at the shell `{q = m²}`
  no matter which route is taken. Closing the reduction therefore still
  requires the shell datum, exactly as recorded in the corpus's axiom
  documentation.

This file contains no `sorry` and no `axiom`.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Set Function Filter
open scoped Topology NNReal ENNReal

variable {H : HilbertSpace} {Labels : FieldLabels}

/-! ## Geometry (copied verbatim from `MassGapEvidence.lean`) -/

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

theorem measurableSet_time_le (R : ℝ) : MeasurableSet {p | time p ≤ R} :=
  (isClosed_le time_cont continuous_const).measurableSet

@[fun_prop] lemma continuous_minkowskiSquare : Continuous minkowskiSquare := by
  unfold minkowskiSquare; fun_prop

/-- The open time slab is open. -/
theorem isOpen_time_lt (m : ℝ) : IsOpen {p : Spacetime | time p < m} :=
  isOpen_lt time_cont continuous_const

theorem measurableSet_time_ge (m : ℝ) :
    MeasurableSet ({p : Spacetime | m ≤ time p} : Set Spacetime) := by
  have h : ({p : Spacetime | m ≤ time p} : Set Spacetime) =
      {p : Spacetime | ¬(time p < m)} := by
    ext p
    simp only [Set.mem_setOf_eq, not_lt]
  rw [h]
  exact (isOpen_time_lt m).measurableSet.compl

/-! ## The Lorentz-intertwining node (copied from `MassGap.lean` /
`TimeDilation.lean`) -/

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

/-- **The Lorentz pullback of spectral pairings** — granted the (missing)
intertwining datum (copied from `TimeDilation.lean`). -/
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

/-! ## The rate machinery (copied verbatim from `MassGapEvidence.lean`) -/

/-- The exponentially damped total mass of a state's diagonal measure. -/
def dampedMass (T : WightmanTheory H Labels) (ψ : H.carrier) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (-(s * time p))) ∂(T.energyMomentum.diagonal ψ)

/-- The uniform exponential bound defining the rate. -/
def RateBound (T : WightmanTheory H Labels) (ψ : H.carrier) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∃ C : ℝ≥0, ∃ s₀ : ℝ, ∀ s ≥ s₀,
    dampedMass T ψ s ≤ ENNReal.ofReal ((C : ℝ) * Real.exp (-m * s))

/-- The uniform exponential rate of decay. -/
def LaplaceRate (T : WightmanTheory H Labels) (ψ : H.carrier) : ℝ :=
  sSup {m : ℝ | RateBound T ψ m}

/-- The diagonal measure of any state is supported on the closed forward cone. -/
theorem diagonal_le_cone (T : WightmanTheory H Labels) (hW0 : T.W0) (ψ : H.carrier) :
    (T.energyMomentum.diagonal ψ) (Set.compl forwardCone) = 0 := by
  have hmeas : MeasurableSet (Set.compl forwardCone) := measurableSet_forwardCone.compl
  have h0 : T.energyMomentum.projection (Set.compl forwardCone) = 0 :=
    hW0.positiveEnergy
  have hdi := T.energyMomentum.diagonalIdentity hmeas ψ
  simp only [h0, zero_apply, inner_zero_right] at hdi
  have hreal : (T.energyMomentum.diagonal ψ).real (Set.compl forwardCone) = 0 :=
    Complex.ofReal_eq_zero.mp hdi
  have hne : (T.energyMomentum.diagonal ψ) (Set.compl forwardCone) ≠ ∞ :=
    measure_ne_top _ _
  exact measureReal_eq_zero_iff hne |>.mp hreal

/-- For `s ≥ 0` the damped mass is dominated by the total mass. -/
theorem dampedMass_le_total (T : WightmanTheory H Labels) (hW0 : T.W0) (ψ : H.carrier)
    {s : ℝ} (hs : 0 ≤ s) : dampedMass T ψ s ≤ (T.energyMomentum.diagonal ψ) Set.univ := by
  set μ : Measure Spacetime := T.energyMomentum.diagonal ψ with hμdef
  have hcone_time : ∀ p : Spacetime, p ∈ forwardCone → 0 ≤ time p := by
    intro p hp
    simp only [forwardCone, Set.mem_setOf_eq] at hp
    exact le_trans (norm_nonneg _) hp
  have hrestrict : (∫⁻ p in Set.compl forwardCone,
      ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ) = 0 := by
    rw [Measure.restrict_zero_set (diagonal_le_cone T hW0 ψ), lintegral_zero_measure]
  have hsplit : ∫⁻ p in forwardCone, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ +
      ∫⁻ p in Set.compl forwardCone, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ =
      ∫⁻ p, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ :=
    lintegral_add_compl (fun p => ENNReal.ofReal (Real.exp (-(s * time p)))) measurableSet_forwardCone
  calc dampedMass T ψ s = ∫⁻ p, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ := rfl
    _ = ∫⁻ p in forwardCone, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ +
          ∫⁻ p in Set.compl forwardCone, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ := hsplit.symm
    _ = ∫⁻ p in forwardCone, ENNReal.ofReal (Real.exp (-(s * time p))) ∂μ := by
          rw [hrestrict, add_zero]
    _ ≤ ∫⁻ p in forwardCone, (1 : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' measurableSet_forwardCone fun p hp => by
            refine ENNReal.ofReal_le_one.mpr ?_
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (hcone_time p hp)))
    _ = μ forwardCone := by rw [setLIntegral_const forwardCone 1, one_mul]
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)

/-- The rate set is nonempty: `m = 0` is admissible. -/
theorem rateSet_nonempty (T : WightmanTheory H Labels) (hW0 : T.W0) (ψ : H.carrier) :
    {m : ℝ | RateBound T ψ m}.Nonempty := by
  have hne : (T.energyMomentum.diagonal ψ) Set.univ ≠ ∞ := measure_ne_top _ _
  have hgoal : ∀ s : ℝ, 0 ≤ s → dampedMass T ψ s ≤
      ENNReal.ofReal ((ENNReal.toReal ((T.energyMomentum.diagonal ψ) Set.univ) : ℝ) *
        Real.exp (-(0 : ℝ) * s)) := by
    intro s hs
    refine le_trans (dampedMass_le_total (T := T) hW0 ψ hs) ?_
    rw [show Real.exp (-(0 : ℝ) * s) = (1 : ℝ) from by simp, mul_one]
    exact le_of_eq (ENNReal.ofReal_toReal hne).symm
  refine ⟨0, le_refl 0, ⟨⟨ENNReal.toReal ((T.energyMomentum.diagonal ψ) Set.univ),
    ENNReal.toReal_nonneg⟩, 0, fun s hs => hgoal s hs⟩⟩

/-- Pointwise Chebyshev domination: on the slab `{time ≤ R}` the integrand is
bounded below by its value at `R`. -/
theorem slab_chebyshev (T : WightmanTheory H Labels) (ψ : H.carrier) {s : ℝ} (hs : 0 ≤ s)
    (R : ℝ) :
    ENNReal.ofReal (Real.exp (-(s * R))) * (T.energyMomentum.diagonal ψ) {p | time p ≤ R} ≤
      dampedMass T ψ s := by
  have hpt : ∀ p : Spacetime,
      {p | time p ≤ R}.indicator (fun _ => ENNReal.ofReal (Real.exp (-(s * R)))) p ≤
        ENNReal.ofReal (Real.exp (-(s * time p))) := by
    intro p
    by_cases hp : time p ≤ R
    · have hind : {p | time p ≤ R}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(s * R)))) p =
          ENNReal.ofReal (Real.exp (-(s * R))) := by
        simp [hp]
      rw [hind]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hx : s * time p ≤ s * R := mul_le_mul_of_nonneg_left hp hs
      exact neg_le_neg hx
    · have hind : {p | time p ≤ R}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(s * R)))) p = 0 := by
        simp [hp]
      rw [hind]
      exact zero_le
  calc ENNReal.ofReal (Real.exp (-(s * R))) * (T.energyMomentum.diagonal ψ) {p | time p ≤ R}
      = ∫⁻ p, {p | time p ≤ R}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(s * R)))) p ∂(T.energyMomentum.diagonal ψ) :=
        (lintegral_indicator_const (measurableSet_time_le R)
          (ENNReal.ofReal (Real.exp (-(s * R))))).symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-(s * time p))) ∂(T.energyMomentum.diagonal ψ) :=
        lintegral_mono (Pi.le_def.mpr hpt)

/-- A sub-supremum of the rate set. -/
theorem exists_lt_of_rate (T : WightmanTheory H Labels) (hW0 : T.W0) (ψ : H.carrier)
    {R m : ℝ} (hR : R < m) (hm : m ≤ LaplaceRate T ψ) :
    ∃ a : ℝ, a ∈ {m : ℝ | RateBound T ψ m} ∧ R < a :=
  exists_lt_of_lt_csSup (rateSet_nonempty T hW0 ψ) (lt_of_lt_of_le hR hm)

/-- **The slab half, read from a rate bound directly.** A rate bound at `a`
forces every slab `{time ≤ R}` with `R < a` to be null. -/
theorem rateBound_slab_null (T : WightmanTheory H Labels) (ψ : H.carrier)
    {a R : ℝ} (hbound : RateBound T ψ a) (hR : R < a) :
    (T.energyMomentum.diagonal ψ) {p | time p ≤ R} = 0 := by
  obtain ⟨-, ⟨C, s₀, hbound⟩⟩ := hbound
  have hapos : 0 < a - R := by linarith
  have hprod : ∀ t : ℝ,
      ENNReal.ofReal (Real.exp (t * R)) * ENNReal.ofReal (Real.exp (-(t * R))) = 1 := by
    intro t
    have hsum : t * R + -(t * R) = 0 := by ring
    have hex : Real.exp (t * R) * Real.exp (-(t * R)) = 1 := by
      rw [← Real.exp_add, hsum, Real.exp_zero]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hex, ENNReal.ofReal_one]
  have hgoal' : ∀ t : ℝ, Real.exp (t * R) * ((C : ℝ) * Real.exp (-a * t)) =
      (C : ℝ) * Real.exp (-((a - R) * t)) := by
    intro t
    have hlift : -((a - R) * t) = t * R + -a * t := by ring
    rw [hlift, Real.exp_add]
    ring
  have hgoal : ∀ t : ℝ, ENNReal.ofReal (Real.exp (t * R)) *
      ENNReal.ofReal ((C : ℝ) * Real.exp (-a * t)) =
      ENNReal.ofReal ((C : ℝ) * Real.exp (-((a - R) * t))) := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact congrArg ENNReal.ofReal (hgoal' t)
  have hkey : ∀ t : ℝ, max s₀ 0 ≤ t → (T.energyMomentum.diagonal ψ) {p | time p ≤ R} ≤
      ENNReal.ofReal ((C : ℝ) * Real.exp (-((a - R) * t))) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (le_max_right s₀ 0) ht
    have htb : s₀ ≤ t := le_trans (le_max_left s₀ 0) ht
    have h1 := (slab_chebyshev T ψ ht0 R).trans (hbound t htb)
    calc (T.energyMomentum.diagonal ψ) {p | time p ≤ R}
        = ENNReal.ofReal (Real.exp (t * R)) *
            (ENNReal.ofReal (Real.exp (-(t * R))) *
              (T.energyMomentum.diagonal ψ) {p | time p ≤ R}) := by
          rw [← mul_assoc, hprod t, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (t * R)) *
            ENNReal.ofReal ((C : ℝ) * Real.exp (-a * t)) :=
          mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (t * R)))
      _ = ENNReal.ofReal ((C : ℝ) * Real.exp (-((a - R) * t))) := hgoal t
  have hgeo : Filter.Tendsto (fun n : ℕ => (Real.exp (-(a - R : ℝ))) ^ n) Filter.atTop
      (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith : (-(a - R : ℝ)) < 0))
  have hshift : Filter.Tendsto
      (fun n : ℕ => Real.exp (-((a - R) * (max s₀ 0 + (n : ℝ))))) Filter.atTop (𝓝 (0 : ℝ)) := by
    have hid : ∀ n : ℕ, Real.exp (-((a - R) * (max s₀ 0 + (n : ℝ)))) =
        (Real.exp (-((a - R) * max s₀ 0)) : ℝ) * (Real.exp (-(a - R : ℝ))) ^ n := by
      intro n
      rw [show -((a - R) * (max s₀ 0 + (n : ℝ)))
          = -((a - R) * max s₀ 0) + (n : ℝ) * (-(a - R)) by ring,
        Real.exp_add, Real.exp_nat_mul]
    have htwo : Filter.Tendsto
        (fun n : ℕ => (Real.exp (-((a - R) * max s₀ 0)) : ℝ) * (Real.exp (-(a - R : ℝ))) ^ n)
        Filter.atTop (𝓝 ((Real.exp (-((a - R) * max s₀ 0)) : ℝ) * 0)) :=
      Filter.Tendsto.const_mul (Real.exp (-((a - R) * max s₀ 0))) hgeo
    rw [mul_zero] at htwo
    exact Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => (hid n).symm) htwo
  have hg : Filter.Tendsto
      (fun n : ℕ => (C : ℝ) * Real.exp (-((a - R) * (max s₀ 0 + (n : ℝ))))) Filter.atTop
      (𝓝 (0 : ℝ)) :=
    by simpa using Filter.Tendsto.const_mul (C : ℝ) hshift
  have hfine : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal
        ((C : ℝ) * Real.exp (-((a - R) * (max s₀ 0 + (n : ℕ)))))) Filter.atTop
      (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.tendsto_ofReal hg
  have hseq : ∀ n : ℕ, (T.energyMomentum.diagonal ψ) {p | time p ≤ R} ≤
      ENNReal.ofReal ((C : ℝ) * Real.exp (-((a - R) * (max s₀ 0 + (n : ℕ))))) :=
    fun n => hkey (max s₀ 0 + (n : ℕ)) (le_add_of_nonneg_right (by positivity))
  exact le_antisymm (by
    have hb2 := ge_of_tendsto hfine (Filter.Eventually.of_forall hseq)
    simpa using hb2) zero_le

/-- Positive rates force nullity of every time slab below them. -/
theorem slab_null_of_rate (T : WightmanTheory H Labels) (hW0 : T.W0) (ψ : H.carrier)
    {m R : ℝ} (hm : m ≤ LaplaceRate T ψ) (hR : R < m) :
    (T.energyMomentum.diagonal ψ) {p | time p ≤ R} = 0 := by
  by_cases hnn : 0 ≤ R
  · obtain ⟨a, hmem, hRa⟩ := exists_lt_of_rate T hW0 ψ hR hm
    exact rateBound_slab_null T ψ hmem hRa
  · -- For `R < 0` the slab lies outside the forward cone, hence is null.
    have hsub : {p | time p ≤ R} ⊆ (Set.compl forwardCone) := by
      intro p hp
      simp only [Set.mem_setOf_eq] at hp
      intro hc
      simp only [forwardCone, Set.mem_setOf_eq] at hc
      have hnorm := norm_nonneg (spatial p)
      have hrl : R < 0 := lt_of_not_ge hnn
      linarith
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq (diagonal_le_cone T hW0 ψ)))
      zero_le

/-- Slab form of the gap condition: all slabs strictly below the rate are null. -/
theorem slabNull_of_rate (T : WightmanTheory H Labels) (hW0 : T.W0) (m : ℝ)
    (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ) (ψ : H.carrier) :
    (T.energyMomentum.diagonal ψ) {p | p ∈ forwardCone ∧ time p < m} = 0 := by
  have hcover : {p | p ∈ forwardCone ∧ time p < m} ⊆
      ⋃ n : ℕ, {p | time p ≤ m - 1 / ((n : ℝ) + 1)} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    obtain ⟨hcone, hlt⟩ := hp
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (m - time p))
    have hp' : (0 : ℝ) < m - time p := by linarith
    have hn' : (1 : ℝ) < (n : ℝ) * (m - time p) := by
      rw [div_lt_iff₀ hp'] at hn
      exact hn
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) < m - time p := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact Set.mem_iUnion.mpr ⟨n, by simp only [Set.mem_setOf_eq]; linarith⟩
  have hunion : (T.energyMomentum.diagonal ψ)
      (⋃ n : ℕ, {p | time p ≤ m - 1 / ((n : ℝ) + 1)}) = 0 :=
    measure_iUnion_null (fun n => slab_null_of_rate T hW0 ψ (hrate ψ)
      (show m - 1 / ((n : ℝ) + 1) < m by
        have := div_pos one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1); linarith))
  exact le_antisymm ((measure_mono hcover).trans (le_of_eq hunion)) zero_le

/-! ## The refutation audit I: the rate method is exact, hence irrefutable -/

/-- **The refutation-test form of the slab half.** Any spectral mass at low
time caps the Laplace rate from above: `μ{t ≤ R} ≠ 0` forces `rate ≤ R`.
Contrapositive of `slab_null_of_rate` — the two together say the method is
*exact*: it detects precisely the low-time spectral mass, no more, no less. -/
theorem rate_le_of_lowTime_mass (T : WightmanTheory H Labels) (hW0 : T.W0)
    (ψ : H.carrier) {R : ℝ} (hmeas : (T.energyMomentum.diagonal ψ) {p | time p ≤ R} ≠ 0) :
    LaplaceRate T ψ ≤ R := by
  refine le_of_not_gt fun hlt => hmeas ?_
  exact slab_null_of_rate T hW0 ψ le_rfl hlt

/-- **The massless boundary.** A state whose spectral weight reaches
arbitrarily low times has no positive rate: the method yields nothing for a
massless sector, and cannot be tricked into one. Exactness of the method at
the edge `m = 0`. -/
theorem massless_no_positive_rate (T : WightmanTheory H Labels) (hW0 : T.W0)
    (ψ : H.carrier)
    (h : ∀ R : ℝ, 0 < R → (T.energyMomentum.diagonal ψ) {p | time p ≤ R} ≠ 0) :
    ¬ (0 < LaplaceRate T ψ) := by
  intro hpos
  have hcap := rate_le_of_lowTime_mass T hW0 ψ (h (LaplaceRate T ψ / 2) (by linarith))
  linarith

/-! ## The polarization engine (route 2's discharge technique) -/

/-- **Polarization engine.** Two continuous linear maps agreeing on all
"diagonal" pairings `⟪ψ, P ψ⟫ = ⟪ψ, Q ψ⟫` are equal. The proof is the
complex polarization identity, carried out by hand: applying the hypothesis
to `x + y` gives `⟪x, D y⟫ + ⟪y, D x⟫ = 0`, applying it to `x + i•y` and
using `conj I = -I` gives `i⟪x, D y⟫ − i⟪y, D x⟫ = 0`; together
`2i⟪x, D y⟫ = 0`, so every matrix element of `D = P − Q` vanishes. -/
theorem ext_of_inner_map {P Q : H.carrier →L[ℂ] H.carrier}
    (h : ∀ ψ : H.carrier, inner ℂ ψ (P ψ) = inner ℂ ψ (Q ψ)) : P = Q := by
  have hzero : ∀ ψ : H.carrier, inner ℂ ψ ((P - Q) ψ) = 0 := by
    intro ψ
    have hψ := h ψ
    rw [sub_apply, inner_sub_right, hψ, sub_self]
  have hcross : ∀ x y : H.carrier, inner ℂ x ((P - Q) y) + inner ℂ y ((P - Q) x) = 0 := by
    intro x y
    have h1 := hzero (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hzero x, hzero y,
      add_zero, zero_add] at h1
    exact h1
  have hsep : ∀ x y : H.carrier, inner ℂ x ((P - Q) y) = 0 := by
    intro x y
    have h2 := hzero (x + Complex.I • y)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      hzero x, hzero y] at h2
    simp only [mul_zero, add_zero, zero_add] at h2
    have hI : (starRingEnd ℂ) (Complex.I : ℂ) = -(Complex.I : ℂ) := by
      simp [Complex.conj_I]
    rw [hI] at h2
    have h1 := hcross x y
    have hB : inner ℂ y ((P - Q) x) = -inner ℂ x ((P - Q) y) := by
      linear_combination h1
    rw [hB] at h2
    have h4 : (2 : ℂ) * (Complex.I * inner ℂ x ((P - Q) y)) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h4 with h20 | hIA
    · exact absurd h20 (by norm_num)
    · rcases mul_eq_zero.mp hIA with hI0 | hA0
      · exact absurd hI0 (by norm_num)
      · exact hA0
  refine ContinuousLinearMap.ext fun z => ?_
  have hz : (P - Q) z = 0 := inner_self_eq_zero.mp (hsep ((P - Q) z) z)
  rw [sub_apply, sub_eq_zero] at hz
  exact hz

/-! ## Route 2: the generator approach (infinitesimal level) -/

/-- **Route 2 datum — the generator approach.** Only the *inner products*
of the states transformed by the (self-adjoint-generator-generated) unitaries
are assumed: for every measurable region and every state,
`⟪U†ψ, E(A) U†ψ⟫ = ⟪ψ, E(L⁻¹A) ψ⟫`. This is exactly the infinitesimal
transformation law's integrated form; no operator-level identification is
assumed. -/
structure GeneratorDatum (T : WightmanTheory H Labels) where
  pairing : ∀ (g : T.poincare.Symmetry) {A : Set Spacetime}, MeasurableSet A →
    ∀ ψ : H.carrier,
      inner ℂ ((T.poincare.onStates g).adjoint ψ)
        ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) =
      inner ℂ ψ ((T.energyMomentum.projection
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A)) ψ)

/-- The adjoint moves across the inner product. -/
theorem inner_adjoint_flip (T : WightmanTheory H Labels) (g : T.poincare.Symmetry)
    (ψ z : H.carrier) :
    inner ℂ ψ ((T.poincare.onStates g) z) =
      inner ℂ ((T.poincare.onStates g).adjoint ψ) z := by
  have h := ContinuousLinearMap.adjoint_inner_right (T.poincare.onStates g).adjoint ψ z
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- **Route 2 discharge.** The generator pairing determines the full operator
intertwining by polarization. -/
theorem generators_intertwines (T : WightmanTheory H Labels) (d : GeneratorDatum T) :
    LorentzIntertwines T := by
  intro g A hA
  refine ext_of_inner_map fun ψ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [inner_adjoint_flip T g ψ
    ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))]
  exact (d.pairing g hA ψ).symm

/-! ## Route 1: the reconstruction approach -/

/-- **Route 1 datum — the Wightman reconstruction approach.** A unitary
representation is *given* (`rep`, recorded as continuous linear equivs — every
unitary is one), agrees with the public action on states
(`agrees`), and is covariant for the energy-momentum PVM (`covariant`). -/
structure ReconstructionDatum (T : WightmanTheory H Labels) where
  rep : T.poincare.Symmetry → (H.carrier ≃L[ℂ] H.carrier)
  agrees : ∀ g : T.poincare.Symmetry,
    (rep g).toContinuousLinearMap = T.poincare.onStates g
  covariant : ∀ (g : T.poincare.Symmetry) {A : Set Spacetime}, MeasurableSet A →
    T.energyMomentum.projection (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A) =
      (rep g).toContinuousLinearMap.comp
        ((T.energyMomentum.projection A).comp (rep g).toContinuousLinearMap.adjoint)

/-- **Route 1 discharge.** Identification of the reconstructed unitaries with
the public action immediately yields the intertwining. -/
theorem reconstruction_intertwines (T : WightmanTheory H Labels)
    (d : ReconstructionDatum T) : LorentzIntertwines T := by
  intro g A hA
  have hc := d.covariant g hA
  rw [d.agrees g] at hc
  exact hc

/-! ## Route 3: the lattice → continuum approach -/

/-- The isometric sandwich estimate driving the limit passage: for an
isometry `V` and any `W`,
`V X − W Y = V (X − Y) + (V Y − W Y)`, so
`‖V X − W Y‖ ≤ ‖X − Y‖ + ‖V Y − W Y‖`. -/
theorem norm_sandwich_isometry {V : H.carrier →L[ℂ] H.carrier}
    (hV : ∀ z : H.carrier, ‖V z‖ = ‖z‖) (W : H.carrier →L[ℂ] H.carrier)
    (X Y : H.carrier) :
    ‖V X - W Y‖ ≤ ‖X - Y‖ + ‖V Y - W Y‖ := by
  have hvec : V X - W Y = V (X - Y) + (V Y - W Y) := by
    rw [map_sub]
    abel
  calc ‖V X - W Y‖ = ‖V (X - Y) + (V Y - W Y)‖ := by rw [hvec]
    _ ≤ ‖V (X - Y)‖ + ‖V Y - W Y‖ := norm_add_le _ _
    _ = ‖X - Y‖ + ‖V Y - W Y‖ := by rw [hV]

/-- **Route 3 datum — the lattice → continuum approach** ("currently the most
realistic" per the note). Approximate isometries `approx a g` on the lattice
Hilbert space already intertwine the PVM at each spacing `a`, and converge
strongly — together with their adjoints — to the continuum unitaries. -/
structure LatticeDatum (T : WightmanTheory H Labels) where
  approx : ℕ → T.poincare.Symmetry → H.carrier →L[ℂ] H.carrier
  isometry : ∀ (a : ℕ) (g : T.poincare.Symmetry) (z : H.carrier), ‖approx a g z‖ = ‖z‖
  intertwines : ∀ (a : ℕ) (g : T.poincare.Symmetry) {A : Set Spacetime}, MeasurableSet A →
    T.energyMomentum.projection (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A) =
      (approx a g).comp ((T.energyMomentum.projection A).comp (approx a g).adjoint)
  converges : ∀ (g : T.poincare.Symmetry) (ψ : H.carrier),
    Filter.Tendsto (fun a => approx a g ψ) Filter.atTop (nhds (T.poincare.onStates g ψ))
  convergesAdjoint : ∀ (g : T.poincare.Symmetry) (ψ : H.carrier),
    Filter.Tendsto (fun a => (approx a g).adjoint ψ) Filter.atTop
      (nhds ((T.poincare.onStates g).adjoint ψ))

/-- **Route 3 discharge.** The approximants' common value is the continuum
pullback operator; the sandwich estimate shows the same sequence converges to
the continuum pushed-forward operator; uniqueness of limits identifies them. -/
theorem lattice_intertwines (T : WightmanTheory H Labels) (d : LatticeDatum T) :
    LorentzIntertwines T := by
  obtain ⟨approx, hiso, hintertwines, hconv, hconvAdj⟩ := d
  intro g A hA
  refine ContinuousLinearMap.ext fun ψ => ?_
  have hL : ∀ a : ℕ,
      T.energyMomentum.projection
          (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A) ψ =
        (approx a g) ((T.energyMomentum.projection A) ((approx a g).adjoint ψ)) := by
    intro a
    have h0 := DFunLike.congr_fun (hintertwines a g hA) ψ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h0
    exact h0
  have hy : Filter.Tendsto (fun a : ℕ =>
      (T.energyMomentum.projection A) ((approx a g).adjoint ψ)) Filter.atTop
      (nhds ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))) :=
    Filter.Tendsto.comp ((T.energyMomentum.projection A).continuous.tendsto
      ((T.poincare.onStates g).adjoint ψ)) (hconvAdj g ψ)
  have hd1 : Filter.Tendsto (fun a : ℕ =>
      (T.energyMomentum.projection A) ((approx a g).adjoint ψ) -
        (T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))
      Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.sub hy
      (show Filter.Tendsto (fun _ : ℕ =>
        (T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) Filter.atTop
          (nhds ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))) from
        tendsto_const_nhds)
    simpa using h
  have hn1 : Filter.Tendsto (fun a : ℕ =>
      ‖(T.energyMomentum.projection A) ((approx a g).adjoint ψ) -
        (T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)‖)
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hd1
  have hn2 : Filter.Tendsto (fun a : ℕ =>
      ‖(approx a g) ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) -
        (T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ))‖) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun a : ℕ =>
        (approx a g) ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) -
          (T.poincare.onStates g) ((T.energyMomentum.projection A)
            ((T.poincare.onStates g).adjoint ψ))) Filter.atTop (nhds 0) := by
      have h := Filter.Tendsto.sub
        (hconv g ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)))
        (show Filter.Tendsto (fun _ : ℕ => (T.poincare.onStates g)
            ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))) Filter.atTop
            (nhds ((T.poincare.onStates g) ((T.energyMomentum.projection A)
              ((T.poincare.onStates g).adjoint ψ)))) from
          tendsto_const_nhds)
      simpa using h
    exact tendsto_zero_iff_norm_tendsto_zero.mp h2
  have hsum : Filter.Tendsto (fun a : ℕ =>
      ‖(T.energyMomentum.projection A) ((approx a g).adjoint ψ) -
        (T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)‖ +
      ‖(approx a g) ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) -
        (T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ))‖) Filter.atTop (nhds 0) := by
    simpa using hn1.add hn2
  have hbound : ∀ a : ℕ,
      ‖(approx a g) ((T.energyMomentum.projection A) ((approx a g).adjoint ψ)) -
        (T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ))‖ ≤
      ‖(T.energyMomentum.projection A) ((approx a g).adjoint ψ) -
        (T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)‖ +
      ‖(approx a g) ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ)) -
        (T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ))‖ :=
    fun a => norm_sandwich_isometry (hiso a g) _ _ _
  have hzero2 : Filter.Tendsto (fun a : ℕ =>
      ‖(approx a g) ((T.energyMomentum.projection A) ((approx a g).adjoint ψ)) -
        (T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ))‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) from
        tendsto_const_nhds) hsum (fun a => norm_nonneg _) hbound
  have hfinal : Filter.Tendsto (fun a : ℕ =>
      (approx a g) ((T.energyMomentum.projection A) ((approx a g).adjoint ψ)) -
        (T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ))) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hzero2
  have hlim : Filter.Tendsto (fun a : ℕ =>
      (approx a g) ((T.energyMomentum.projection A) ((approx a g).adjoint ψ))) Filter.atTop
      (nhds ((T.poincare.onStates g) ((T.energyMomentum.projection A)
        ((T.poincare.onStates g).adjoint ψ)))) := by
    have h := Filter.Tendsto.add hfinal
      (show Filter.Tendsto (fun _ : ℕ => (T.poincare.onStates g)
        ((T.energyMomentum.projection A) ((T.poincare.onStates g).adjoint ψ))) Filter.atTop
        (nhds ((T.poincare.onStates g) ((T.energyMomentum.projection A)
          ((T.poincare.onStates g).adjoint ψ)))) from
        tendsto_const_nhds)
    simpa using h
  have hseqc : Filter.Tendsto (fun a : ℕ =>
      (approx a g) ((T.energyMomentum.projection A) ((approx a g).adjoint ψ))) Filter.atTop
      (nhds ((T.energyMomentum.projection
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) A)) ψ)) :=
    Filter.Tendsto.congr (fun a => hL a) tendsto_const_nhds
  exact tendsto_nhds_unique hseqc hlim

/-! ## The trichotomy — all three routes at once -/

/-- **The intertwining trichotomy.** The three strategies of the note, as
three genuinely different data: identification (reconstruction), polarization
(generators), limit passage (lattice → continuum). -/
inductive IntertwiningRoute (T : WightmanTheory H Labels) : Type where
  | reconstruction : ReconstructionDatum T → IntertwiningRoute T
  | generators : GeneratorDatum T → IntertwiningRoute T
  | lattice : LatticeDatum T → IntertwiningRoute T

/-- **Any of the three routes discharges the premise** `LorentzIntertwines`.
One case split over the trichotomy. -/
theorem intertwines_of_route (T : WightmanTheory H Labels) (r : IntertwiningRoute T) :
    LorentzIntertwines T := by
  rcases r with d | d | d
  · exact reconstruction_intertwines T d
  · exact generators_intertwines T d
  · exact lattice_intertwines T d

/-! ## The subdivision: the bare slab and its pullbacks -/

/-- **The bare open slab is null, unconditionally given the rate.** The cone
part is the proved slab half; the complement is null by `W0`. No intertwining
enters. -/
theorem bareSlabNull (T : WightmanTheory H Labels) (hW0 : T.W0) (m : ℝ)
    (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ) (ψ : H.carrier) :
    (T.energyMomentum.diagonal ψ) {p : Spacetime | time p < m} = 0 := by
  have hmeas : MeasurableSet ({p : Spacetime | time p < m} : Set Spacetime) := by
    have h : {p : Spacetime | time p < m} = {p : Spacetime | m ≤ time p}ᶜ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    rw [h]
    exact (isClosed_le continuous_const time_cont).measurableSet.compl
  have hsplit : {p : Spacetime | time p < m} =
      ({p : Spacetime | p ∈ forwardCone ∧ time p < m} ∪
        {p : Spacetime | p ∉ forwardCone ∧ time p < m} : Set Spacetime) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  have hmeas2 : MeasurableSet
      ({p : Spacetime | p ∉ forwardCone ∧ time p < m} : Set Spacetime) :=
    measurableSet_forwardCone.compl.inter hmeas
  have hd : Disjoint {p : Spacetime | p ∈ forwardCone ∧ time p < m}
      {p : Spacetime | p ∉ forwardCone ∧ time p < m} := by
    refine Set.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [Set.mem_setOf_eq] at hp1 hp2
    exact hp2.1 hp1.1
  have h2 : (T.energyMomentum.diagonal ψ)
      {p : Spacetime | p ∉ forwardCone ∧ time p < m} = 0 := by
    have hsub : {p : Spacetime | p ∉ forwardCone ∧ time p < m} ⊆
        Set.compl forwardCone := by
      intro p hp
      simp only [Set.mem_setOf_eq] at hp
      exact hp.1
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq (diagonal_le_cone T hW0 ψ)))
      zero_le
  rw [hsplit, measure_union hd hmeas2, slabNull_of_rate T hW0 m hrate ψ, h2, add_zero]

/-- **The pullback of the bare open slab is null, granted any route.** The
inner-product pairing transfers nullity across the intertwining (the same
chain as `gap_boost_invariant` in `TimeDilation.lean`). -/
theorem pullback_openSlab_null (T : WightmanTheory H Labels) (hW0 : T.W0) (m : ℝ)
    (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ) (ψ : H.carrier)
    (hI : LorentzIntertwines T) (g : T.poincare.Symmetry) :
    (T.energyMomentum.diagonal ψ)
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime)
        {p : Spacetime | time p < m}) = 0 := by
  have hmeas : MeasurableSet ({p : Spacetime | time p < m} : Set Spacetime) := by
    have h : {p : Spacetime | time p < m} = {p : Spacetime | m ≤ time p}ᶜ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    rw [h]
    exact (isClosed_le continuous_const time_cont).measurableSet.compl
  have hmeasPre := hmeas.preimage (lorentzOf T g).continuous.measurable
  have hpair := lorentz_pullback T hI g hmeas ψ
  have hslab := bareSlabNull T hW0 m hrate ((T.poincare.onStates g).adjoint ψ)
  have hrealU : (T.energyMomentum.diagonal ((T.poincare.onStates g).adjoint ψ)).real
      {p : Spacetime | time p < m} = 0 := by
    have hne : (T.energyMomentum.diagonal ((T.poincare.onStates g).adjoint ψ))
        {p : Spacetime | time p < m} ≠ ∞ := measure_ne_top _ _
    exact measureReal_eq_zero_iff hne |>.mpr hslab
  have hid := T.energyMomentum.diagonalIdentity hmeas ((T.poincare.onStates g).adjoint ψ)
  rw [hrealU] at hid
  rw [hpair] at hid
  have hinner : inner ℂ ψ ((T.energyMomentum.projection
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime)
        {p : Spacetime | time p < m})) ψ) = 0 := by
    simpa using hid.symm
  have hreal : (T.energyMomentum.diagonal ψ).real
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime)
        {p : Spacetime | time p < m}) = 0 := by
    have hid2 := T.energyMomentum.diagonalIdentity hmeasPre ψ
    rw [hinner] at hid2
    exact Complex.ofReal_eq_zero.mp hid2
  have hne : (T.energyMomentum.diagonal ψ)
      (Set.preimage (lorentzOf T g : Spacetime → Spacetime)
        {p : Spacetime | time p < m}) ≠ ∞ := measure_ne_top _ _
  exact measureReal_eq_zero_iff hne |>.mp hreal

/-! ## The strict wedge and the boost covering -/

/-- The strict wedge: forward-cone points at or beyond the gap time whose
Minkowski square is *strictly* below `m²` — exactly the part of the wedge the
boost covering can reach. -/
def strictWedge (m : ℝ) : Set Spacetime :=
  {p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p < m ^ 2}

/-- The boost covering condition: the strict wedge is covered by the
pullbacks of the open time slab under the Lorentz parts of the symmetries.
This is the covering the corpus's axiom documentation motivates; here it is
isolated as an explicit hypothesis rather than assumed silently. -/
def boostCoverCondition (T : WightmanTheory H Labels) (m : ℝ) : Prop :=
  strictWedge m ⊆ ⋃ g : T.poincare.Symmetry,
    Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m}

/-- **The Lindelöf subdivision: countably many boosts suffice.** The pullback
slabs are open subsets of the second-countable space `Spacetime`, so the
continuum of boosts in the covering reduces — provably, by
`isOpen_iUnion_countable` — to a countable subfamily before the measure
argument. Under route + rate + cover, the strict wedge is null. -/
theorem strictWedgeNull_of_route_of_cover (T : WightmanTheory H Labels) (hW0 : T.W0)
    (m : ℝ) (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ) (ψ : H.carrier)
    (r : IntertwiningRoute T) (hcover : boostCoverCondition T m) :
    (T.energyMomentum.diagonal ψ) (strictWedge m) = 0 := by
  have hI := intertwines_of_route T r
  obtain ⟨T', hT'c, hT'⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun g : T.poincare.Symmetry =>
      Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m})
    (fun g => (isOpen_time_lt m).preimage (lorentzOf T g).continuous)
  have hsub : strictWedge m ⊆ ⋃ g ∈ T',
      Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m} := by
    rw [hT']
    exact hcover
  have hunion : (T.energyMomentum.diagonal ψ) (⋃ g ∈ T',
      Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m}) = 0 := by
    rw [measure_biUnion_null_iff hT'c]
    intro g _
    exact pullback_openSlab_null T hW0 m hrate ψ hI g
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hunion)) zero_le

/-! ## The shell that survives — the irreducible residue -/

/-- The massless wedge — the target region of the corpus's declared axiom
`wedgeNull_of_rate_of_intertwines` in `MassGap.lean`. -/
def wedgeRegion (m : ℝ) : Set Spacetime :=
  {p | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p ≤ m ^ 2}

/-- Coordinate time decomposes over the invariant and the spatial part:
`t² = τ² + ‖x‖²` (copied from `TimeDilation.lean`). -/
theorem sq_time_eq (p : Spacetime) :
    (time p) ^ 2 = minkowskiSquare p + ‖spatial p‖ ^ 2 := by
  unfold minkowskiSquare
  ring

/-- **The rest point is the maximal clock of its invariant** (copied from
`TimeDilation.lean`): every displacement of Minkowski square `m²` inside the
cone has coordinate time at least `m`. -/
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

/-- The rest point at time `m`: zero spatial momentum (copied from
`MassGapEvidence.lean`). -/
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

/-- **The rest point sits exactly on the shell `q = m²`.** -/
theorem restPoint_square {m : ℝ} (hm0 : 0 < m) : minkowskiSquare (restPoint m) = m ^ 2 := by
  obtain ⟨-, htime⟩ := rest_point_core (m := m) hm0
  have hz : ∀ i : SpaceAxis,
      (Pi.single (M := fun _ : Axis => ℝ) timeAxis m) i.castSucc = 0 :=
    fun i => Pi.single_eq_of_ne (M := fun _ : Axis => ℝ) (Fin.castSucc_ne_last i) m
  have hco : WithLp.ofLp (spatial (restPoint m)) = 0 :=
    funext fun i => hz i
  have hsz : spatial (restPoint m) = 0 := by
    rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞))
      (x := spatial (restPoint m))]
    rw [hco, WithLp.toLp_zero]
  unfold minkowskiSquare
  rw [htime, norm_eq_zero.mpr hsz]
  ring

/-- The rest point lives in the wedge — on its shell (copied from
`MassGapEvidence.lean`). -/
theorem restPoint_mem_wedge {m : ℝ} (hm0 : 0 < m) : restPoint m ∈ wedgeRegion m := by
  obtain ⟨hcone, htime⟩ := rest_point_core (m := m) hm0
  have hz : ∀ i : SpaceAxis,
      (Pi.single (M := fun _ : Axis => ℝ) timeAxis m) i.castSucc = 0 :=
    fun i => Pi.single_eq_of_ne (M := fun _ : Axis => ℝ) (Fin.castSucc_ne_last i) m
  have hco : WithLp.ofLp (spatial (restPoint m)) = 0 := funext fun i => hz i
  have hsz : spatial (restPoint m) = 0 := by
    rw [← WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) (x := spatial (restPoint m))]
    rw [hco, WithLp.toLp_zero]
  refine ⟨hcone, htime.ge, ?_⟩
  unfold minkowskiSquare
  rw [htime, norm_eq_zero.mpr hsz]
  simp

/-- **Every Lorentz map dilates the shell point.** Any linear map preserving
the Minkowski square and the forward cone sends `restPoint m` to a point of
coordinate time at least `m` — the rest point is the maximal clock of its
invariant, in every frame. -/
theorem restPoint_shell_dilated {L : Spacetime →L[ℝ] Spacetime}
    (hsq : ∀ x, minkowskiSquare (L x) = minkowskiSquare x)
    (hcone : ∀ x, L x ∈ forwardCone ↔ x ∈ forwardCone) {m : ℝ} (hm0 : 0 < m) :
    m ≤ time (L (restPoint m)) := by
  have hcone0 : L (restPoint m) ∈ forwardCone :=
    (hcone (restPoint m)).mpr (rest_point_core (m := m) hm0).1
  have hsq2 : minkowskiSquare (L (restPoint m)) = m ^ 2 := by
    rw [hsq, restPoint_square hm0]
  exact rest_maximal hcone0 hm0.le hsq2

/-- **The shell point is in no pullback slab.** No Lorentz map of the
admissible kind can put `restPoint m` below the gap time: the covering
cannot reach the shell, not even with all boosts at once. -/
theorem shell_not_captured {L : Spacetime →L[ℝ] Spacetime}
    (hsq : ∀ x, minkowskiSquare (L x) = minkowskiSquare x)
    (hcone : ∀ x, L x ∈ forwardCone ↔ x ∈ forwardCone) {m : ℝ} (hm0 : 0 < m) :
    L (restPoint m) ∉ {p : Spacetime | time p < m} := by
  have hdil := restPoint_shell_dilated hsq hcone hm0
  intro hp
  simp only [Set.mem_setOf_eq] at hp
  linarith

/-- The rest point is not even in the strict wedge: the shell is exactly the
part the strict subdivision discards. -/
theorem restPoint_not_mem_strictWedge {m : ℝ} (hm0 : 0 < m) :
    restPoint m ∉ strictWedge m := by
  intro hp
  simp only [strictWedge, Set.mem_setOf_eq] at hp
  rw [restPoint_square hm0] at hp
  exact absurd hp.2.2 (lt_irrefl _)

/-- **The wedge splits into the captured strict part and the shell.** -/
theorem wedge_split (m : ℝ) :
    wedgeRegion m ⊆ strictWedge m ∪
      {p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p = m ^ 2} := by
  intro p hp
  simp only [wedgeRegion, Set.mem_setOf_eq] at hp
  obtain ⟨hcone, hge, hsq⟩ := hp
  rcases lt_or_eq_of_le hsq with hlt | heq
  · refine Set.mem_union_left _ ?_
    simp only [strictWedge, Set.mem_setOf_eq]
    exact ⟨hcone, hge, hlt⟩
  · refine Set.mem_union_right _ ?_
    simp only [Set.mem_setOf_eq]
    exact ⟨hcone, hge, heq⟩

/-- **The substantiated conclusion.** Route + rate + cover reduce the wedge
to its shell: the strict part is null, and the remaining mass — if any —
lives entirely on the shell `{q = m²}`, which no pullback slab reaches. -/
theorem wedgeNull_of_route_of_cover_of_shell (T : WightmanTheory H Labels) (hW0 : T.W0)
    (m : ℝ) (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ) (ψ : H.carrier)
    (r : IntertwiningRoute T) (hcover : boostCoverCondition T m)
    (hshell : (T.energyMomentum.diagonal ψ)
      {p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p = m ^ 2} = 0) :
    (T.energyMomentum.diagonal ψ) (wedgeRegion m) = 0 := by
  have h1 := strictWedgeNull_of_route_of_cover T hW0 m hrate ψ r hcover
  have hmeas1 : MeasurableSet (strictWedge m) := by
    have hEq : strictWedge m = forwardCone ∩ {p : Spacetime | m ≤ time p} ∩
        {p : Spacetime | minkowskiSquare p < m ^ 2} := by
      ext p
      simp only [strictWedge, Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hEq]
    exact ((measurableSet_forwardCone.inter (measurableSet_time_ge m)).inter
      (isOpen_lt continuous_minkowskiSquare continuous_const).measurableSet)
  have hmeas2 : MeasurableSet ({p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧
      minkowskiSquare p = m ^ 2} : Set Spacetime) := by
    have hEq : ({p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧
        minkowskiSquare p = m ^ 2} : Set Spacetime) =
        forwardCone ∩ {p : Spacetime | m ≤ time p} ∩
          {p : Spacetime | minkowskiSquare p = m ^ 2} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hEq]
    exact ((measurableSet_forwardCone.inter (measurableSet_time_ge m)).inter
      (isClosed_eq continuous_minkowskiSquare continuous_const).measurableSet)
  have hd : Disjoint (strictWedge m) {p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧
      minkowskiSquare p = m ^ 2} := by
    refine Set.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [strictWedge, Set.mem_setOf_eq] at hp1
    simp only [Set.mem_setOf_eq] at hp2
    rw [hp2.2.2] at hp1
    exact absurd hp1.2.2 (lt_irrefl _)
  have hunion : (T.energyMomentum.diagonal ψ) (strictWedge m ∪
      {p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p = m ^ 2}) = 0 := by
    rw [measure_union hd hmeas2, h1, hshell, add_zero]
  exact le_antisymm ((measure_mono (wedge_split m)).trans (le_of_eq hunion)) zero_le

/-- **The capture verdict — what the subdivision substantiates.** Under route
+ rate + cover: the strict wedge is null; the rest point sits in the wedge
but not in the strict wedge; and every admissible Lorentz map dilates the
rest point to coordinate time `≥ m`, so no pullback slab captures the shell.
Everything below the shell `{q = m²}` is captured; the shell is the exact
irreducible residue. -/
theorem captureVerdict (T : WightmanTheory H Labels) (hW0 : T.W0) (m : ℝ) (hpos : 0 < m)
    (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ) (ψ : H.carrier) (r : IntertwiningRoute T)
    (hcover : boostCoverCondition T m) :
    (T.energyMomentum.diagonal ψ) (strictWedge m) = 0 ∧
    restPoint m ∈ wedgeRegion m ∧ restPoint m ∉ strictWedge m ∧
    ∀ L : Spacetime →L[ℝ] Spacetime, (∀ x, minkowskiSquare (L x) = minkowskiSquare x) →
      (∀ x, L x ∈ forwardCone ↔ x ∈ forwardCone) →
      m ≤ time (L (restPoint m)) ∧ L (restPoint m) ∉ {p : Spacetime | time p < m} := by
  refine ⟨strictWedgeNull_of_route_of_cover T hW0 m hrate ψ r hcover,
    restPoint_mem_wedge hpos, restPoint_not_mem_strictWedge hpos, ?_⟩
  intro L hsq hcone
  exact ⟨restPoint_shell_dilated hsq hcone hpos, shell_not_captured hsq hcone hpos⟩


/-! ## Audit II (fourteenth pass): the shell as the exact residual

The status report asserts two identities in prose that the preceding layer
carried only inline inside a nullity proof: the wedge is the *disjoint
union* of the strict wedge and the shell, and consequently the shell
measure is the exact residual of the whole rate-and-covering method —
`μ(wedgeRegion m) = μ(shellRegion m)` once the strict wedge is null. This
audit promotes both to standalone theorems, for an *arbitrary* measure on
spacetime, and closes the assembled chain with its final biconditional:
under the machinery (any intertwining route + uniform rate + boost cover),
wedge nullity and shell nullity are the same condition. Combined with
`massGap_iff_wedgeNull` (`MassGapEvidence.lean`), the mass gap itself is,
under the machinery, exactly the shell datum — one boundary statement, the
irreducible residue the report describes.
-/

/-- The shell of the wedge, named: the mass shell `q = m²` inside the cone
at time at least `m` (the region the wedge-split theorems above carry
inline). The rest point lives here, and no admissible Lorentz map pulls it
below the slab. -/
def shellRegion (m : ℝ) : Set Spacetime :=
  {p | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p = m ^ 2}

theorem measurableSet_shellRegion (m : ℝ) : MeasurableSet (shellRegion m) := by
  have hEq : shellRegion m =
      forwardCone ∩ {p : Spacetime | m ≤ time p} ∩
        {p : Spacetime | minkowskiSquare p = m ^ 2} := by
    ext p
    simp only [shellRegion, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  rw [hEq]
  exact ((measurableSet_forwardCone.inter (measurableSet_time_ge m)).inter
    (isClosed_eq continuous_minkowskiSquare continuous_const).measurableSet)

theorem measurableSet_strictWedge (m : ℝ) : MeasurableSet (strictWedge m) := by
  have hEq : strictWedge m =
      forwardCone ∩ {p : Spacetime | m ≤ time p} ∩
        {p : Spacetime | minkowskiSquare p < m ^ 2} := by
    ext p
    simp only [strictWedge, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  rw [hEq]
  exact ((measurableSet_forwardCone.inter (measurableSet_time_ge m)).inter
    (isOpen_lt continuous_minkowskiSquare continuous_const).measurableSet)

/-- The wedge is exactly the disjoint union of the strict wedge and the
shell: `q ≤ m²` splits into `q < m²` and `q = m²`. -/
theorem wedge_eq_strict_union_shell (m : ℝ) :
    wedgeRegion m = strictWedge m ∪ shellRegion m := by
  ext p
  constructor
  · intro hp
    rcases wedge_split m hp with hp | hp
    · exact Set.mem_union_left _ hp
    · exact Set.mem_union_right _ hp
  · intro hp
    rcases hp with hp | hp
    · simp only [wedgeRegion, strictWedge, Set.mem_setOf_eq] at hp ⊢
      exact ⟨hp.1, hp.2.1, le_of_lt hp.2.2⟩
    · simp only [wedgeRegion, shellRegion, Set.mem_setOf_eq] at hp ⊢
      exact ⟨hp.1, hp.2.1, le_of_eq hp.2.2⟩

theorem strictWedge_disjoint_shell (m : ℝ) :
    Disjoint (strictWedge m) (shellRegion m) :=
  Set.disjoint_left.mpr fun p hp1 hp2 => by
    simp only [strictWedge, Set.mem_setOf_eq] at hp1
    simp only [shellRegion, Set.mem_setOf_eq] at hp2
    rw [hp2.2.2] at hp1
    exact absurd hp1.2.2 (lt_irrefl _)

/-- **The residual identity (for every measure).** The wedge weight is the
sum of the strict-wedge weight and the shell weight — no overlap, no gap.
This is pure measure theory: it holds for every measure on spacetime,
spectral or not. -/
theorem measure_wedge_eq_add_shell (μ : Measure Spacetime) (m : ℝ) :
    μ (wedgeRegion m) = μ (strictWedge m) + μ (shellRegion m) := by
  rw [wedge_eq_strict_union_shell]
  exact measure_union (strictWedge_disjoint_shell m)
    (measurableSet_shellRegion m)

/-- **The shell is the exact residual.** Once the strict wedge is null —
which the assembled machinery (any route + uniform rate + boost cover)
delivers — the wedge weight equals the shell weight: the entire
rate-and-covering method captures everything strictly below the shell and
its residue is exactly the shell. -/
theorem measure_wedge_eq_shell (μ : Measure Spacetime) (m : ℝ)
    (hnull : μ (strictWedge m) = 0) :
    μ (wedgeRegion m) = μ (shellRegion m) := by
  rw [measure_wedge_eq_add_shell, hnull, zero_add]

/-- **The final biconditional of the assembled chain.** Under the machinery
(any intertwining route + the uniform rate datum + the boost cover), wedge
nullity and shell nullity are the same condition, for every state: what the
subdivision-and-covering method must still be given is exactly the shell
datum, no more and no less. -/
theorem wedgeNull_iff_shellNull_of_machinery (T : WightmanTheory H Labels)
    (hW0 : T.W0) {m : ℝ} (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ)
    (r : IntertwiningRoute T) (hcover : boostCoverCondition T m) (ψ : H.carrier) :
    (T.energyMomentum.diagonal ψ) (wedgeRegion m) = 0
      ↔ (T.energyMomentum.diagonal ψ) (shellRegion m) = 0 := by
  have hstrict : (T.energyMomentum.diagonal ψ) (strictWedge m) = 0 :=
    strictWedgeNull_of_route_of_cover T hW0 m hrate ψ r hcover
  have hkey := measure_wedge_eq_shell (T.energyMomentum.diagonal ψ) m hstrict
  constructor
  · intro h
    rw [← hkey]
    exact h
  · intro h
    rw [hkey, h]

/-! ## Audit III (twentieth pass): the full chain closed at the level of all states

The preceding audits closed the chain link by link; this pass closes its
last ∀-level gap. Under the machinery (any intertwining route + the uniform
rate datum + the boost cover), wedge nullity and shell nullity are the same
condition not only per state (Audit II) but uniformly: the shell datum for
every state is equivalent to the wedge datum for every state. Combined with
`massGap_iff_shellNull_of_strictNull` in `MassGapEvidence.lean`, this is
the full proof's final form: route + rate + cover + shell datum ⇔ the mass
gap, with no intermediate datum left. -/

/-- **(G20-2) The uniform closure of the machinery.** Under the machinery,
the shell datum for every state implies the wedge datum for every state,
and conversely — the ∀-level form of `wedgeNull_iff_shellNull_of_machinery`,
obtained by lifting it through the quantifier. -/
theorem wedgeNull_all_iff_shellNull_all_of_machinery (T : WightmanTheory H Labels)
    (hW0 : T.W0) {m : ℝ} (hrate : ∀ ψ : H.carrier, m ≤ LaplaceRate T ψ)
    (r : IntertwiningRoute T) (hcover : boostCoverCondition T m) :
    (∀ ψ : H.carrier, (T.energyMomentum.diagonal ψ) (shellRegion m) = 0) ↔
      (∀ ψ : H.carrier, (T.energyMomentum.diagonal ψ) (wedgeRegion m) = 0) := by
  constructor
  · intro h ψ
    exact (wedgeNull_iff_shellNull_of_machinery T hW0 hrate r hcover ψ).mpr (h ψ)
  · intro h ψ
    exact (wedgeNull_iff_shellNull_of_machinery T hW0 hrate r hcover ψ).mp (h ψ)

end YangMills
end
