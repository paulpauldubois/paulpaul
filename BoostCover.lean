import ChallengeSpec
/-!
# The boost covering — explicitly constructing the covering maps

Round 11 of the completion protocol ("Full proof"). Round 10
(`IntertwiningTrichotomy.lean`) isolated the hypothesis
`boostCoverCondition`: the strict wedge `{p ∈ forwardCone | m ≤ time p ∧
minkowskiSquare p < m^2}` is covered by the pullbacks of the open time slab
`{time < m}` under the Lorentz parts of the symmetries. That condition was
**unchecked**: if no Lorentz map can pull a point of the strict wedge into
the slab `{time < m}`, the covering is empty, the Lindelöf reduction is
vacuous, and the round-10 "capture" of the mass-gap shell is fake.

This module eliminates that vacuity risk by **constructing the covering
boosts explicitly** in the public coordinate language:

* `boostMap u c s` — the explicit boost along the unit direction `u` with
  `c*c = 1 + s*s`, `0 < c`, `|s| < c`, acting by
  `t' = c*t - s*⟪u, x⟫`, `x' = x + ((c-1)⟪u,x⟫ - s*t) u`.
* `boost_square` — the boost preserves the Minkowski square exactly (the
  `S^2` coefficient is `(c-1)(c+1) - s^2 = 0` by `c*c = 1 + s*s`; no
  Cauchy-Schwarz is needed).
* `boost_cone` — the boost preserves the forward cone in both directions.
* `exists_cover_map` — **the main theorem**: for every point `p` of the
  strict wedge there is an explicit boost reducing its time coordinate
  below `m`. Two exhaustive cases: if `minkowskiSquare p > 0` the boost
  with `(c, s) = (t/√q, ‖x‖/√q)` sends `time p` to `√q < m`; if
  `minkowskiSquare p = 0` the lightlike case is handled by the explicit
  pair `(c₀, s₀) = (√(1+s₀²), t/(2m)+1)` sending `time p` to
  `t/(c₀+s₀) ≤ t/(2s₀) < m`.
* `BoostRealizes` / `boostCoverCondition_of_boostRealizes` — the one-step
  datum connecting geometric boosts to a theory's symmetry group: if the
  group realizes every square-preserving cone-preserving linear map, the
  round-10 covering condition holds. The vacuity crack is closed: the
  covering condition is provably satisfiable-shaped, its content is
  reduced to one named group-realization datum.
* `diagonal_strictWedge_null_of_cover` — the Lindelöf completion at the
  diagonal-measure level, so that this module together with the round-10
  chain (`strictWedgeNull_of_route_of_cover`) gives the full
  construction-to-nullity assembly.

The residual is unchanged and now precisely isolated: the mass shell
`{time = m}` (the boundary `strictWedge` cannot see, by
`restPoint_not_mem_strictWedge`-type witnesses) and the group-realization
datum `BoostRealizes`. This file contains no `sorry` and no `axiom`;
nothing is assumed.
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

/-- The open time slab is open. -/
theorem isOpen_time_lt (m : ℝ) : IsOpen {p : Spacetime | time p < m} :=
  isOpen_lt time_cont continuous_const

/-! ## Component calculus of the public coordinates -/

/-- The norm squared on `Space` as a component sum. -/
lemma norm_sq_sum (x : Space) : ‖x‖ ^ 2 = ∑ i : SpaceAxis, (x i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq x

/-- The spatial norm squared as a component sum. -/
lemma spatial_norm_sq_sum (x : Spacetime) :
    ‖spatial x‖ ^ 2 = ∑ i : SpaceAxis, (spatial x) i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (spatial x)

/-- The real inner product on `Space` as a component sum. -/
lemma inner_eq_sum_real (x y : Space) : inner ℝ x y = ∑ i : SpaceAxis, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, mul_comm]

/-! ## The boost along a unit direction -/

/-- The boost component function: time component `c*t - s*⟪u,x⟫`, spatial
components `x_j + ((c-1)⟪u,x⟫ - s*t) u_j`. -/
def boostFun (u : Space) (c s : ℝ) (v : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun i : Axis =>
    if h : i.val = 3 then c * time v - s * inner ℝ u (spatial v)
    else v i + (c - 1) * inner ℝ u (spatial v) * u ⟨i.val, by have := i.isLt; omega⟩
        - s * time v * u ⟨i.val, by have := i.isLt; omega⟩)

/-- Componentwise description of the boost. -/
theorem boostFun_ofLp (u : Space) (c s : ℝ) (v : Spacetime) (i : Axis) :
    WithLp.ofLp (boostFun u c s v) i =
      (if h : i.val = 3 then c * time v - s * inner ℝ u (spatial v)
       else WithLp.ofLp v i
           + (c - 1) * inner ℝ u (spatial v) * WithLp.ofLp u ⟨i.val, by have := i.isLt; omega⟩
           - s * time v * WithLp.ofLp u ⟨i.val, by have := i.isLt; omega⟩) := rfl

theorem boostFun_add (u : Space) (c s : ℝ) (a b : Spacetime) :
    boostFun u c s (a + b) = boostFun u c s a + boostFun u c s b := by
  have htime : time (a + b) = time a + time b := rfl
  have hinn : inner ℝ u (spatial (a + b)) =
      inner ℝ u (spatial a) + inner ℝ u (spatial b) := by
    rw [show spatial (a + b) = spatial a + spatial b from rfl, inner_add_right]
  show WithLp.toLp 2 (fun i : Axis => _) = _
  apply congrArg (WithLp.toLp 2)
  funext i
  show WithLp.ofLp (boostFun u c s (a + b)) i
    = WithLp.ofLp (boostFun u c s a) i + WithLp.ofLp (boostFun u c s b) i
  rw [boostFun_ofLp, boostFun_ofLp, boostFun_ofLp]
  by_cases h : i.val = 3
  · simp only [dif_pos h, htime, hinn]
    ring
  · simp only [dif_neg h, WithLp.ofLp_add, Pi.add_apply, htime, hinn]
    ring

theorem boostFun_smul (u : Space) (c s r : ℝ) (a : Spacetime) :
    boostFun u c s (r • a) = r • boostFun u c s a := by
  have htime : time (r • a) = r * time a := rfl
  have hinn : inner ℝ u (spatial (r • a)) = r * inner ℝ u (spatial a) := by
    rw [show spatial (r • a) = r • spatial a from rfl, real_inner_smul_right]
  show WithLp.toLp 2 (fun i : Axis => _) = _
  apply congrArg (WithLp.toLp 2)
  funext i
  show WithLp.ofLp (boostFun u c s (r • a)) i = r * WithLp.ofLp (boostFun u c s a) i
  rw [boostFun_ofLp, boostFun_ofLp]
  by_cases h : i.val = 3
  · simp only [dif_pos h, htime, hinn]
    ring
  · simp only [dif_neg h, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, htime, hinn]
    ring

/-- **The explicit boost**: a continuous linear self-map of spacetime,
depending on the unit direction `u` and the pair `(c, s)` with `c*c =
1 + s*s`. -/
def boostMap (u : Space) (c s : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := boostFun u c s
      map_add' := boostFun_add u c s
      map_smul' := boostFun_smul u c s }

/-- The time coordinate of the boost. -/
theorem boost_time (u : Space) (c s : ℝ) (v : Spacetime) :
    time (boostMap u c s v) = c * time v - s * inner ℝ u (spatial v) := by
  rw [show time (boostMap u c s v) = WithLp.ofLp (boostMap u c s v) timeAxis from rfl,
      show WithLp.ofLp (boostMap u c s v) timeAxis
        = WithLp.ofLp (boostFun u c s v) timeAxis from rfl,
      boostFun_ofLp]
  rw [dif_pos (by rfl : (timeAxis : Axis).val = 3)]

/-- The spatial coordinates of the boost. -/
theorem boost_spatial (u : Space) (c s : ℝ) (v : Spacetime) (j : SpaceAxis) :
    (spatial (boostMap u c s v)) j = (spatial v) j
      + (c - 1) * inner ℝ u (spatial v) * u j - s * time v * u j := by
  rw [show (spatial (boostMap u c s v)) j
        = WithLp.ofLp (boostMap u c s v) j.castSucc from rfl,
      show (spatial v) j = WithLp.ofLp v j.castSucc from rfl,
      show WithLp.ofLp (boostMap u c s v) j.castSucc
        = WithLp.ofLp (boostFun u c s v) j.castSucc from rfl,
      boostFun_ofLp]
  have hj1 : ((j.castSucc : Axis).val) = j.val := rfl
  have hj2 := j.isLt
  have hn : ¬((j.castSucc : Axis).val = 3) := by omega
  rw [dif_neg hn]
  rfl

/-! ## The boost preserves the Minkowski square and the cone -/

/-- **The boost preserves the Minkowski square exactly.** The spatial part
of the image is `x + γu` with `γ = (c-1)⟪u,x⟫ - s*t`, so the image square is
`t'^2 - (‖x‖^2 + 2γ⟪u,x⟫ + γ^2)`; the coefficient of `⟪u,x⟫^2` is
`s^2 - (c-1)(c+1) = 0` by `c*c = 1 + s*s`. No Cauchy-Schwarz is needed. -/
theorem boost_square {u : Space} {c s : ℝ} (hu : ‖u‖ = 1) (hc2 : c * c = 1 + s * s)
    (v : Spacetime) :
    minkowskiSquare (boostMap u c s v) = minkowskiSquare v := by
  have hspEq : spatial (boostMap u c s v)
      = spatial v + ((c - 1) * inner ℝ u (spatial v) - s * time v) • u := by
    show WithLp.toLp 2 (fun i : SpaceAxis => _) = _
    apply congrArg (WithLp.toLp 2)
    funext j
    show WithLp.ofLp (spatial (boostMap u c s v)) j
      = WithLp.ofLp (spatial v) j
        + ((c - 1) * inner ℝ u (spatial v) - s * time v) * WithLp.ofLp u j
    rw [boost_spatial]
    ring
  have hnorm : ‖spatial (boostMap u c s v)‖ ^ 2
      = ‖spatial v‖ ^ 2
        + 2 * ((c - 1) * inner ℝ u (spatial v) - s * time v) * inner ℝ u (spatial v)
        + ((c - 1) * inner ℝ u (spatial v) - s * time v) ^ 2 := by
    rw [hspEq, norm_add_sq_real, real_inner_smul_right, real_inner_comm u (spatial v),
        norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    ring
  show time (boostMap u c s v) ^ 2 - ‖spatial (boostMap u c s v)‖ ^ 2
    = time v ^ 2 - ‖spatial v‖ ^ 2
  rw [boost_time, hnorm]
  linear_combination (time v ^ 2 - inner ℝ u (spatial v) ^ 2) * hc2

/-- **The boost preserves the forward cone in both directions.** Forward:
`t' = c*t - s⟪u,x⟫ ≥ t(c - |s|) ≥ 0` by Cauchy-Schwarz on the unit vector,
and the square is preserved. Backward: cone membership of the image forces
`t ≥ 0` (else the image time would be `t(c-|s|) < 0`), and the preserved
square gives `‖x‖ ≤ t`. -/
theorem boost_cone {u : Space} {c s : ℝ} (hu : ‖u‖ = 1) (hc2 : c * c = 1 + s * s)
    (hsc : |s| < c) (v : Spacetime) :
    v ∈ forwardCone ↔ boostMap u c s v ∈ forwardCone := by
  simp only [forwardCone, Set.mem_setOf_eq]
  have hCS : |inner ℝ u (spatial v)| ≤ ‖u‖ * ‖spatial v‖ := abs_real_inner_le_norm u (spatial v)
  rw [hu, one_mul] at hCS
  have hsq : time (boostMap u c s v) ^ 2 - ‖spatial (boostMap u c s v)‖ ^ 2
      = time v ^ 2 - ‖spatial v‖ ^ 2 := boost_square hu hc2 v
  constructor
  · intro hcone
    have ht0 : 0 ≤ time v := le_trans (norm_nonneg _) hcone
    have hSle : s * inner ℝ u (spatial v) ≤ |s| * time v := by
      have h1 : s * inner ℝ u (spatial v) ≤ |s * inner ℝ u (spatial v)| := le_abs_self _
      rw [abs_mul] at h1
      calc s * inner ℝ u (spatial v) ≤ |s| * |inner ℝ u (spatial v)| := h1
        _ ≤ |s| * ‖spatial v‖ := mul_le_mul_of_nonneg_left hCS (abs_nonneg s)
        _ ≤ |s| * time v := mul_le_mul_of_nonneg_left hcone (abs_nonneg s)
    have ht'0 : 0 ≤ time (boostMap u c s v) := by
      rw [boost_time]
      nlinarith [hSle, sub_nonneg.mpr (le_of_lt hsc), ht0]
    refine le_of_not_gt fun hgt => ?_
    have hX'0 : 0 ≤ ‖spatial (boostMap u c s v)‖ := norm_nonneg _
    have hsum : 0 < time (boostMap u c s v) + ‖spatial (boostMap u c s v)‖ := by linarith
    have hprod : (time (boostMap u c s v) - ‖spatial (boostMap u c s v)‖)
        * (time (boostMap u c s v) + ‖spatial (boostMap u c s v)‖) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hsum
    have hrw : (time (boostMap u c s v) - ‖spatial (boostMap u c s v)‖)
        * (time (boostMap u c s v) + ‖spatial (boostMap u c s v)‖)
        = time (boostMap u c s v) ^ 2 - ‖spatial (boostMap u c s v)‖ ^ 2 := by ring
    rw [hrw] at hprod
    have hq0 : 0 ≤ time v ^ 2 - ‖spatial v‖ ^ 2 := by
      have h2 : ‖spatial v‖ ^ 2 ≤ time v ^ 2 := (sq_le_sq₀ (norm_nonneg _) ht0).mpr hcone
      linarith
    have hneg : time v ^ 2 - ‖spatial v‖ ^ 2 < 0 := hsq.symm.trans_lt hprod
    linarith [hneg, hq0]
  · intro hcone'
    have ht'0 : 0 ≤ time (boostMap u c s v) := le_trans (norm_nonneg _) hcone'
    have hq0 : 0 ≤ time v ^ 2 - ‖spatial v‖ ^ 2 := by
      have h1 : 0 ≤ time (boostMap u c s v) ^ 2 - ‖spatial (boostMap u c s v)‖ ^ 2 := by
        have h2 : ‖spatial (boostMap u c s v)‖ ^ 2 ≤ time (boostMap u c s v) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) ht'0).mpr hcone'
        linarith
      linarith [hsq, h1]
    rcases le_or_gt 0 (time v) with ht0 | htneg
    · have hYt2 : ‖spatial v‖ ^ 2 ≤ time v ^ 2 := by linarith
      calc ‖spatial v‖ = Real.sqrt (‖spatial v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (time v ^ 2) := Real.sqrt_le_sqrt hYt2
        _ = time v := Real.sqrt_sq ht0
    · exfalso
      have hYneg : ‖spatial v‖ ≤ -time v := by
        have hYt2 : ‖spatial v‖ ^ 2 ≤ (-time v) ^ 2 := by rw [neg_sq]; linarith
        calc ‖spatial v‖ = Real.sqrt (‖spatial v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((-time v) ^ 2) := Real.sqrt_le_sqrt hYt2
          _ = -time v := Real.sqrt_sq (by linarith)
      have h2 : -|s * inner ℝ u (spatial v)| ≤ s * inner ℝ u (spatial v) := by
        have h5 : -(s * inner ℝ u (spatial v)) ≤ |-(s * inner ℝ u (spatial v))| := le_abs_self _
        rw [abs_neg] at h5
        linarith
      rw [abs_mul] at h2
      have hSge : |s| * time v ≤ s * inner ℝ u (spatial v) := by
        calc |s| * time v = -(|s| * (-time v)) := by ring
          _ ≤ -(|s| * ‖spatial v‖) := by nlinarith [hYneg, abs_nonneg s]
          _ ≤ -(|s| * |inner ℝ u (spatial v)|) := by nlinarith [hCS, abs_nonneg s]
          _ ≤ s * inner ℝ u (spatial v) := h2
      have ht'neg : time (boostMap u c s v) < 0 := by
        rw [boost_time]
        have hmul : time v * (c - |s|) < 0 := mul_neg_of_neg_of_pos htneg (sub_pos.mpr hsc)
        have hexp2 : time v * (c - |s|) = c * time v - |s| * time v := by ring
        linarith [hSge, hmul, hexp2]
      linarith

/-! ## The strict wedge and the covering -/

/-- The strict wedge (copied from `IntertwiningTrichotomy.lean`). -/
def strictWedge (m : ℝ) : Set Spacetime :=
  {p : Spacetime | p ∈ forwardCone ∧ m ≤ time p ∧ minkowskiSquare p < m ^ 2}

/-- **The main theorem — the strict wedge is covered by explicit boosts.**
Every point `p` of the strict wedge admits an explicit boost (among the
`boostMap u c s` with `c*c = 1 + s*s`, `0 < c`, `|s| < c`) that preserves
the Minkowski square, preserves the cone, and throws the time coordinate
of `p` strictly below `m`. The two cases are exhaustive and explicit:

* `minkowskiSquare p > 0`: `(c, s) = (t/√q, ‖x‖/√q)` sends `time p` to
  `√q < m` because `q < m^2`.
* `minkowskiSquare p = 0`: `p` is lightlike, so `‖x‖ = t`, and the pair
  `(c₀, s₀) = (√(1+s₀^2), t/(2m)+1)` sends `time p` to
  `t/(c₀+s₀) ≤ t/(2s₀) < m` because `2m·s₀ = t + 2m > t`. -/
theorem exists_cover_map (m : ℝ) (hm0 : 0 < m) {p : Spacetime} (hp : p ∈ strictWedge m) :
    ∃ L : Spacetime →L[ℝ] Spacetime,
      (∀ v, minkowskiSquare (L v) = minkowskiSquare v) ∧
      (∀ v, v ∈ forwardCone ↔ L v ∈ forwardCone) ∧
      time (L p) < m := by
  simp only [strictWedge, Set.mem_setOf_eq] at hp
  obtain ⟨hcone, hmle, hqlt⟩ := hp
  have ht0 : 0 ≤ time p := le_trans (norm_nonneg _) hcone
  have hY0 : 0 ≤ ‖spatial p‖ := norm_nonneg _
  have hsqYt : ‖spatial p‖ ^ 2 ≤ time p ^ 2 := (sq_le_sq₀ hY0 ht0).mpr hcone
  have hqdef : minkowskiSquare p = time p ^ 2 - ‖spatial p‖ ^ 2 := rfl
  have hq0 : 0 ≤ minkowskiSquare p := by rw [hqdef]; linarith
  have hm2 : m ^ 2 ≤ time p ^ 2 := (sq_le_sq₀ hm0.le ht0).mpr hmle
  have hYpos : 0 < ‖spatial p‖ := by
    by_contra hcon
    have hYz : ‖spatial p‖ = 0 := le_antisymm (le_of_not_gt hcon) hY0
    rw [hqdef, hYz, zero_pow two_ne_zero, sub_zero] at hqlt
    linarith [hm2]
  set Y := ‖spatial p‖ with hYdef
  set u := Y⁻¹ • spatial p with hudef
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hYpos), ← hYdef]
    field_simp
  have hSu : inner ℝ u (spatial p) = Y := by
    rw [hudef, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hYdef]
    field_simp
  rcases lt_or_eq_of_le hq0 with hqpos | hqzero
  · -- Case 1: timelike point, boost at the rapidity that reads the rest frame
    set R := Real.sqrt (minkowskiSquare p) with hRdef
    have hR0 : 0 < R := Real.sqrt_pos.mpr hqpos
    have hR2 : R ^ 2 = minkowskiSquare p := Real.sq_sqrt hqpos.le
    have hRne : R ≠ 0 := ne_of_gt hR0
    have hc2 : (time p / R) * (time p / R) = 1 + (Y / R) * (Y / R) := by
      rw [hqdef] at hR2
      field_simp
      linarith [hR2]
    have hYt : Y < time p := by
      rcases le_or_gt (time p) Y with hc | hc
      · exfalso
        have h2 : time p ^ 2 ≤ Y ^ 2 := (sq_le_sq₀ ht0 hY0).mpr hc
        linarith [hqdef, hqpos, h2]
      · exact hc
    have hsc : |Y / R| < time p / R := by
      rw [abs_of_nonneg (by positivity : 0 ≤ Y / R), div_lt_iff₀ hR0]
      field_simp
      exact hYt
    refine ⟨boostMap u (time p / R) (Y / R), boost_square hu1 hc2,
      boost_cone hu1 hc2 hsc, ?_⟩
    have htime : time (boostMap u (time p / R) (Y / R) p) = R := by
      rw [boost_time, hSu]
      field_simp
      linarith [hR2, hqdef]
    rw [htime]
    calc R = Real.sqrt (minkowskiSquare p) := hRdef
      _ < Real.sqrt (m ^ 2) := Real.sqrt_lt_sqrt hqpos.le hqlt
      _ = m := Real.sqrt_sq hm0.le
  · -- Case 2: lightlike point, boost at a fixed rapidity scaled to `m`
    have hYt : Y = time p := by
      have hYle : Y ≤ time p := (sq_le_sq₀ hY0 ht0).mp (by linarith [hqdef, hqzero])
      rcases lt_or_eq_of_le hYle with hc | hc
      · exfalso
        have h2 : Y ^ 2 < time p ^ 2 := (sq_lt_sq₀ hY0 ht0).mpr hc
        linarith [hqdef, hqzero, h2]
      · exact hc
    set s₀ := time p / (2 * m) + 1 with hs₀def
    set c₀ := Real.sqrt (1 + s₀ ^ 2) with hc₀def
    have hs₀pos : 0 < s₀ := by
      have h1 : 0 ≤ time p / (2 * m) := div_nonneg ht0 (by positivity)
      linarith [h1]
    have hc₀2 : c₀ * c₀ = 1 + s₀ * s₀ := by
      have h2 : c₀ ^ 2 = 1 + s₀ ^ 2 :=
        by rw [hc₀def, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + s₀ ^ 2)]
      rw [pow_two, pow_two] at h2
      exact h2
    have hc₀pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
    have hc₀s₀ : s₀ < c₀ := by
      by_contra hcon
      have h1 : c₀ ≤ s₀ := le_of_not_gt hcon
      have h2 : c₀ ^ 2 ≤ s₀ ^ 2 := (sq_le_sq₀ hc₀pos.le (le_of_lt hs₀pos)).mpr h1
      rw [pow_two, pow_two, hc₀2] at h2
      linarith [h2, sq_nonneg s₀]
    have habs : |s₀| < c₀ := by rw [abs_of_pos hs₀pos]; exact hc₀s₀
    refine ⟨boostMap u c₀ s₀, boost_square hu1 hc₀2, boost_cone hu1 hc₀2 habs, ?_⟩
    have htime : time (boostMap u c₀ s₀ p) = time p * (c₀ - s₀) := by
      rw [boost_time, hSu, hYt]
      ring
    rw [htime]
    have hfac : (c₀ - s₀) * (c₀ + s₀) = 1 := by
      have h1 : (c₀ - s₀) * (c₀ + s₀) = c₀ ^ 2 - s₀ ^ 2 := by ring
      rw [h1, pow_two, pow_two, hc₀2]
      ring
    have hkey : time p * (c₀ - s₀) = time p / (c₀ + s₀) := by
      have hden : (0:ℝ) < c₀ + s₀ := by linarith [hs₀pos]
      rw [eq_div_iff (ne_of_gt hden), mul_assoc, hfac, mul_one]
    have hstep : time p / (c₀ + s₀) ≤ time p / (2 * s₀) := by
      have h2s : 2 * s₀ ≤ c₀ + s₀ := by linarith
      rw [div_le_div_iff₀ (by linarith [hs₀pos] : (0:ℝ) < c₀ + s₀)
        (by linarith [hs₀pos] : (0:ℝ) < 2 * s₀)]
      nlinarith [h2s, ht0]
    have h2m : 2 * m * s₀ = time p + 2 * m := by
      rw [hs₀def]
      field_simp
    have hfin : time p / (2 * s₀) < m := by
      rw [div_lt_iff₀ (by linarith [hs₀pos] : (0:ℝ) < 2 * s₀)]
      have h3 : m * (2 * s₀) = time p + 2 * m := by linarith [h2m]
      linarith [h3]
    calc time p * (c₀ - s₀) = time p / (c₀ + s₀) := hkey
      _ ≤ time p / (2 * s₀) := hstep
      _ < m := hfin

/-! ## The covering condition, discharged -/

/-- The Lorentz part of a symmetry (copied from `IntertwiningTrichotomy.lean`). -/
def lorentzOf (T : WightmanTheory H Labels) (g : T.poincare.Symmetry) :
    Spacetime →L[ℝ] Spacetime := (T.poincare.coordinates g).1.val

/-- The boost covering condition (copied from `IntertwiningTrichotomy.lean`). -/
def boostCoverCondition (T : WightmanTheory H Labels) (m : ℝ) : Prop :=
  strictWedge m ⊆ ⋃ g : T.poincare.Symmetry,
    Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m}

/-- **The boost-realization datum.** The one named hypothesis connecting the
explicit geometric boosts of this module to a theory's symmetry group: the
group realizes every Minkowski-square-preserving, cone-preserving linear
map. For the Poincaré group this is the statement that the constructed
boosts are Lorentz transformations; it is the entire remaining
group-theoretic content of the covering. -/
structure BoostRealizes (T : WightmanTheory H Labels) : Prop where
  realizes : ∀ (L : Spacetime →L[ℝ] Spacetime),
    (∀ v, minkowskiSquare (L v) = minkowskiSquare v) →
    (∀ v, v ∈ forwardCone ↔ L v ∈ forwardCone) →
    ∃ g : T.poincare.Symmetry, ∀ v, (lorentzOf T g : Spacetime → Spacetime) v = L v

/-- **The vacuity crack is closed**: under the boost-realization datum the
round-10 covering condition holds — the strict wedge really is covered by
pullbacks of the open time slab under Lorentz maps, via the explicit
boosts of `exists_cover_map`. -/
theorem boostCoverCondition_of_boostRealizes (T : WightmanTheory H Labels)
    (hR : BoostRealizes T) (m : ℝ) (hm0 : 0 < m) : boostCoverCondition T m := by
  intro p hp
  obtain ⟨L, hsq, hcone, htime⟩ := exists_cover_map m hm0 hp
  obtain ⟨g, hg⟩ := hR.realizes L hsq hcone
  refine Set.mem_iUnion.mpr ⟨g, ?_⟩
  show (lorentzOf T g : Spacetime → Spacetime) p ∈ {q : Spacetime | time q < m}
  rw [hg p]
  exact htime

/-- The Lindelöf completion at the diagonal-measure level: under the
covering condition, nullity of every pullback slab implies nullity of the
strict wedge (countably many of the open pullbacks already cover, by
`isOpen_iUnion_countable`, and the measure is countably additive over the
countable subfamily). -/
theorem diagonal_strictWedge_null_of_cover (T : WightmanTheory H Labels) (m : ℝ)
    (ψ : H.carrier) (hcover : boostCoverCondition T m)
    (hnull : ∀ g : T.poincare.Symmetry,
      (T.energyMomentum.diagonal ψ)
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m}) = 0) :
    (T.energyMomentum.diagonal ψ) (strictWedge m) = 0 := by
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
    exact hnull g
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hunion)) zero_le

/-- **The full chain, assembled at this module's level**: boost-realization
datum + covering ⟹ covering condition (proved here, from the explicit
boosts) + per-symmetry slab nullity ⟹ strict-wedge nullity. Combined with
the round-10 chain `strictWedgeNull_of_route_of_cover` (which derives the
slab nullity from the intertwining route and the rate datum), the
construction-to-nullity assembly is complete: the only remaining inputs
are the named data — the route, the rate, and `BoostRealizes`. -/
theorem strictWedge_null_of_boostRealizes (T : WightmanTheory H Labels) (m : ℝ)
    (hm0 : 0 < m) (ψ : H.carrier) (hR : BoostRealizes T)
    (hnull : ∀ g : T.poincare.Symmetry,
      (T.energyMomentum.diagonal ψ)
        (Set.preimage (lorentzOf T g : Spacetime → Spacetime) {p : Spacetime | time p < m}) = 0) :
    (T.energyMomentum.diagonal ψ) (strictWedge m) = 0 :=
  diagonal_strictWedge_null_of_cover T m ψ (boostCoverCondition_of_boostRealizes T hR m hm0) hnull

end YangMills
end
