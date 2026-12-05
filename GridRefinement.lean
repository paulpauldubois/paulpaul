import ChallengeSpec

/-!
# `GridRefinement.lean` — the slab grid at an infinitely fine scale

This module answers the refinement demand inside the repository's public
language (`PublicTheory` + `PublicWilson`, imported through `ChallengeSpec`),
without extra spatial dimensions and without string theory. **Local working
copy — not uploaded.**

The rate method's grid: the proved slab half of the mass-gap reduction
(`slabNull_of_rate` in `MassGapEvidence.lean`) covers the open slab
`{time p < m}` by the countable family of levels
`fineGrid m n = {time p ≤ m - 1/(n+1)}`. The demand: refine the grid to an
infinitely fine scale — the continuum of all cutoffs below `m` — and
consider all factors simultaneously.

The machine-checked verdict:

* `slab_eq_union_fineGrid` — the countable grid **is** the infinitely fine
  refinement: the open slab equals the union of the grid levels exactly.
* `grid_cofinal` — cofinality: for **every** real cutoff `r < m`, some grid
  level contains the whole cutoff-slab `{time ≤ r}`. The countable grid
  dominates the continuum of all factors; nothing is missed between levels.
* `measure_slab_eq_iSup_fineGrid` — continuity from below: the measure of
  the open slab is the supremum of the grid levels' measures. The continuum
  limit is already computed by the countable grid.
* `slabNull_iff_allFactors` — "all factors simultaneously": nullity of the
  open slab ⟺ nullity of **every** continuum factor `{time ≤ r}`, `r < m`.
  Countable additivity is exactly the reason the infinitely refined grid
  buys nothing below the gap scale: the uncountable family of factors
  reduces to the countable grid, provably.
* `boundary_not_captured` / `measure_boundary_split` — the one place no
  refinement from below can reach: the boundary slice `{time = m}`. It is
  nonempty (the rest point `restPoint m` sits there, inside the forward
  cone — the corpus's obstruction witness), it carries the measure
  `μ{time = m}` that the split identity isolates, and it is exactly where
  the mass shell at the gap scale lives: the mass gap is an infimum of the
  spectrum, and an infimum may be attained. Refining the grid cannot decide
  the boundary; only a boundary datum (a computation of the spectral
  projector at the shell) could, and the public API contains none.
* `diagonal_slabNull_iff_allFactors`, `fineGrid_cone_null` — the verdicts
  specialized to the diagonal measure: under the corpus's proved slab
  nullity (the rate method's output under the named datum), every grid
  level inside the cone is null, and the capture below the gap is exactly
  total.

Verdict: the infinitely fine grid is **provably redundant below the gap**
(the countable grid is cofinal and continuity-exact) and **provably silent
at the gap** (the boundary is unreachable from below). The mass gap is
therefore not "captured" by refinement — it is captured by the datum that
bounds the rate, and the boundary at the gap scale is where the datum's
information ends. This file contains no `sorry` and no `axiom`.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Set Function Filter
open scoped Topology NNReal ENNReal

variable {H : HilbertSpace} {Labels : FieldLabels}

/-! ## Geometry copied from the public coordinates (`NegativeTime.lean`) -/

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

/-! ## The grid and the continuum -/

/-- One grid level of the rate method: all points of time at most
`m - 1/(n+1)`. The family over `n : ℕ` is the countable grid the proved
slab half covers the open slab with. -/
def fineGrid (m : ℝ) (n : ℕ) : Set Spacetime := {p : Spacetime | time p ≤ m - 1 / ((n : ℝ) + 1)}

theorem measurableSet_fineGrid (m : ℝ) (n : ℕ) : MeasurableSet (fineGrid m n) :=
  (isClosed_le time_cont continuous_const).measurableSet

/-- Each grid level lies strictly below the scale `m`. -/
theorem fineGrid_sub_slab (m : ℝ) (n : ℕ) :
    fineGrid m n ⊆ {p : Spacetime | time p < m} := by
  intro p hp
  simp only [fineGrid, Set.mem_setOf_eq] at hp ⊢
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The grid is monotone: levels increase toward the scale. -/
theorem fineGrid_mono (m : ℝ) : Monotone (fineGrid m) := by
  intro a b hab p hp
  simp only [fineGrid, Set.mem_setOf_eq] at hp ⊢
  have hcast : ((a : ℝ) + 1) ≤ ((b : ℝ) + 1) := by
    exact_mod_cast Nat.succ_le_succ hab
  have hdiv : (1 : ℝ) / ((b : ℝ) + 1) ≤ (1 : ℝ) / ((a : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hcast
  linarith

/-- **The open slab IS the grid's union.** The countable grid is exactly the
infinitely fine refinement: no point of time below `m` escapes every level,
and no level reaches the scale. -/
theorem slab_eq_union_fineGrid (m : ℝ) :
    {p : Spacetime | time p < m} = ⋃ n : ℕ, fineGrid m n := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, fineGrid]
  constructor
  · intro h
    have hpos : 0 < m - time p := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (m - time p))
    refine ⟨k, ?_⟩
    have hk' : (1 : ℝ) < (k : ℝ) * (m - time p) := by
      rwa [div_lt_iff₀ hpos] at hk
    have h2 : (1 : ℝ) < (m - time p) * ((k : ℝ) + 1) := by
      rw [mul_comm]
      linarith
    have h3 : (1 : ℝ) / ((k : ℝ) + 1) < m - time p := (div_lt_iff₀ (by positivity)).mpr h2
    linarith
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **Cofinality: the grid refines every continuum cutoff.** For every real
cutoff `r < m` some grid level contains the whole cutoff-slab
`{time ≤ r}` — the countable grid dominates the continuum of all factors,
so nothing is missed between levels. -/
theorem grid_cofinal (m : ℝ) : ∀ r : ℝ, r < m →
    ∃ n : ℕ, {p : Spacetime | time p ≤ r} ⊆ fineGrid m n := by
  intro r hr
  have hpos : 0 < m - r := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (m - r))
  refine ⟨k, fun p hp => ?_⟩
  simp only [Set.mem_setOf_eq, fineGrid] at hp ⊢
  have hk' : (1 : ℝ) < (k : ℝ) * (m - r) := by
    rwa [div_lt_iff₀ hpos] at hk
  have h2 : (1 : ℝ) < (m - r) * ((k : ℝ) + 1) := by
    rw [mul_comm]
    linarith
  have h3 : (1 : ℝ) / ((k : ℝ) + 1) < m - r := (div_lt_iff₀ (by positivity)).mpr h2
  linarith

/-! ## All factors simultaneously: the continuum reduces to the grid -/

/-- **All factors simultaneously — and the countable grid suffices.**
Nullity of the open slab holds **iff** nullity holds for *every* continuum
factor `{time ≤ r}`, `r < m`. The uncountable family of factors reduces,
provably, to the countable grid: each grid level is one of the factors, and
the factors' union is covered by the grid (`grid_cofinal` via the slab
identity). This is the machine-checked form of the statement that refining
the grid to an infinitely fine scale buys nothing below the gap scale. -/
theorem slabNull_iff_allFactors (μ : Measure Spacetime) (m : ℝ) :
    μ {p : Spacetime | time p < m} = 0 ↔
      ∀ r : ℝ, r < m → μ {p : Spacetime | time p ≤ r} = 0 := by
  constructor
  · intro h r hr
    refine le_antisymm ?_ zero_le
    refine (measure_mono ?_).trans (le_of_eq h)
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    linarith
  · intro hall
    rw [slab_eq_union_fineGrid m, measure_iUnion_null_iff]
    intro n
    refine hall (m - 1 / ((n : ℝ) + 1)) ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **The continuum limit is already computed by the grid.** Continuity from
below: the measure of the open slab is the supremum of the grid levels'
measures — the infinitely fine scale converges exactly to what the countable
grid measures. -/
theorem measure_slab_eq_iSup_fineGrid (μ : Measure Spacetime) (m : ℝ) :
    μ {p : Spacetime | time p < m} = ⨆ n : ℕ, μ (fineGrid m n) := by
  rw [slab_eq_union_fineGrid m]
  exact (fineGrid_mono m).measure_iUnion

/-! ## The boundary is not capturable -/

/-- The rest point at time `m`: zero spatial momentum (copied from
`MassGap.lean` via `MassGapEvidence.lean`). -/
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

/-- **The boundary slice is not capturable by any refinement from below.**
For `m > 0` the closed slab strictly contains the open slab: the rest point
`restPoint m` — inside the forward cone, exactly on the shell — lies in the
boundary `{time = m}` and no grid level, however fine, reaches it. The gap
scale is an infimum of the spectrum, and an infimum may be attained; the
mass shell at `m` is precisely where one-particle spectral weight may sit. -/
theorem boundary_not_captured {m : ℝ} (hm0 : 0 < m) :
    ({p : Spacetime | time p < m} : Set Spacetime) ⊂ {p : Spacetime | time p ≤ m} := by
  refine Set.ssubset_def.mpr ⟨fun p hp => ?_, ?_⟩
  · simp only [Set.mem_setOf_eq] at hp ⊢
    linarith
  · intro hsub
    obtain ⟨_, htime⟩ := rest_point_core hm0
    have hmem : restPoint m ∈ {p : Spacetime | time p ≤ m} :=
      Set.mem_setOf.mpr (le_of_eq htime)
    have h2 := hsub hmem
    simp only [Set.mem_setOf_eq] at h2
    linarith

/-- The rest point lies in the forward cone: the boundary the grid cannot
reach is inside the cone, on the shell at the gap scale. -/
theorem restPoint_mem_cone {m : ℝ} (hm0 : 0 < m) : restPoint m ∈ forwardCone :=
  (rest_point_core hm0).1

/-- **The split identity.** The closed slab decomposes exactly into the
open slab (which the grid captures) plus the boundary slice (which it
cannot): `μ{time ≤ m} = μ{time < m} + μ{time = m}`. The refinement's
residual — everything it fails to capture — is precisely the boundary
measure. -/
theorem measure_boundary_split (μ : Measure Spacetime) (m : ℝ) :
    μ {p : Spacetime | time p ≤ m} =
      μ {p : Spacetime | time p < m} + μ {p : Spacetime | time p = m} := by
  have hopenEq : {p : Spacetime | time p < m} = {p : Spacetime | m ≤ time p}ᶜ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  have hopen : MeasurableSet {p : Spacetime | time p < m} := by
    rw [hopenEq]
    exact (isClosed_le continuous_const time_cont).measurableSet.compl
  have hbd : MeasurableSet {p : Spacetime | time p = m} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hd : Disjoint {p : Spacetime | time p < m} {p : Spacetime | time p = m} := by
    refine Set.disjoint_left.mpr ?_
    intro p hp1 hp2
    simp only [Set.mem_setOf_eq] at hp1 hp2
    linarith
  have hunion : {p : Spacetime | time p < m} ∪ {p : Spacetime | time p = m} =
      {p : Spacetime | time p ≤ m} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro (h | h)
      · exact le_of_lt h
      · exact le_of_eq h
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr h
  rw [← hunion]
  exact measure_union hd hbd

/-! ## The verdict for the mass gap -/

/-- **The refinement verdict for the rate method's output.** For the
diagonal measure of any state: the open slab below `m` is null **iff** every
continuum factor below `m` is null. The corpus's proved slab nullity (the
rate method's output under the named datum, `MassGapEvidence.lean`) is
therefore exactly as strong as the infinitely refined statement — no
refinement of the grid adds information below the gap scale. -/
theorem diagonal_slabNull_iff_allFactors (T : WightmanTheory H Labels)
    (ψ : H.carrier) (m : ℝ) :
    (T.energyMomentum.diagonal ψ) {p : Spacetime | time p < m} = 0 ↔
      ∀ r : ℝ, r < m → (T.energyMomentum.diagonal ψ) {p : Spacetime | time p ≤ r} = 0 :=
  slabNull_iff_allFactors _ m

/-- Under the corpus's proved slab nullity inside the cone, every grid level
inside the cone is null: the grid captures, level by level, everything the
slab nullity asserts — nothing is left below the scale. -/
theorem fineGrid_cone_null (T : WightmanTheory H Labels) (ψ : H.carrier)
    {m : ℝ}
    (hslab : (T.energyMomentum.diagonal ψ) {p : Spacetime | p ∈ forwardCone ∧ time p < m} = 0)
    (n : ℕ) :
    (T.energyMomentum.diagonal ψ) (fineGrid m n ∩ forwardCone) = 0 := by
  refine le_antisymm ?_ zero_le
  refine (measure_mono ?_).trans (le_of_eq hslab)
  intro p hp
  obtain ⟨hgrid, hcone⟩ := hp
  simp only [fineGrid, Set.mem_setOf_eq] at hgrid ⊢
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨hcone, by linarith⟩

end YangMills
end
