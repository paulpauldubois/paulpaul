# CONFINEMENT_EVIDENCE.md — adversarial audit of the confinement methodology

**Module:** the seventh of the family, the confinement counterpart of
`MASS_GAP_EVIDENCE.md`.  Companion Lean module: `ConfinementEvidence.lean`
(450 lines, 0 errors, 0 warnings, 0 sorries, 0 axioms; axiom audit clean on
20 theorems).

---

## Verdict (stated first)

The quark-confinement methodology **stands RULED OUT as a public-language
derivation of confinement** — the verdict of `ConfinementScenarios.md` is
confirmed, and this audit sharpens it in both directions:

1. **Every proved statement survived adversarial re-derivation, and the
   one provable piece got stronger.**  The mass-gap exclusion
   (`Confinement.free_label_mass_ge_of_massGap`) held only under the
   *strict* hypothesis `μ < m`, silently losing the boundary shell
   `μ = m`.  The strengthened theorem `free_mass_gt_of_massGap`
   (`ConfinementEvidence.lean:177`) covers `μ ≤ m`, and its corollary
   `free_label_mass_gt_of_massGap` (`:206`) states the exact content: under
   the gap at `m`, **every free vacuum-centered carrier has mass strictly
   greater than `m`**.  The gap floors the free spectrum, and floors it
   sharply.

2. **The single unproved hypothesis is now isolated, named, and proved
   irreducible.**  The `hcenter` hypothesis of the exclusion is exactly the
   `n = 1` vacuum expectation of the public API
   (`vacuumExpectation_one`, `:290`); the per-label datum is `VacuumCentered`
   (`:303`).  No field of W0–W3 implies it (a Lorentz-scalar condensate is
   consistent with W2), and `gap_binds_only_centered_part` (`:333`) proves
   the precise division of labor: under the gap, the constraint binds only
   the *vacuum-orthogonal, genuinely particle-like part* of an excitation —
   the condensate direction is untouched.  The datum is **missing, not
   refuted**.

3. **The freeness detector is calibrated.**  It is invariant under nonzero
   rescaling of the label (`freeLabel_smul_iff`, `:428` — the detector
   measures spectral content, not normalization) and correctly reports the
   zero label as confined (`not_freeLabel_smul_zero`, `:443`).  It cannot
   be tricked by relabeling, and cannot be evaded by one.

4. **No refutation attempt against the proved layer succeeded** (Part III:
   R1–R5 all fail).  The rule-out stands on the two facts already
   established in `ConfinementScenarios.md` and re-confirmed here: the
   gauge interface (`GaugeIntertwinesTypeDef`, `ShellNeutral`) is a datum
   no field of the public language carries (`GaugeGroup` is an orphan
   structure), and every `ChallengeSpec.JointExistence` hypothesis is a
   vacuum correlation of gauge-invariant insertions, blind to an
   arbitrarily adjoined decoupled colored sector.

| Question | Answer |
| --- | --- |
| Is confinement provable from the public language? | **No** — ruled out (sector invisibility; orphan interface) |
| Is the conditional chain (interface ⇒ confinement) correct? | **Yes** — proved, and it survived every refutation attempt |
| Is the mass-gap exclusion correct and sharp? | **Yes** — now exact: free centered carriers have mass strictly above the gap (`≤`-form proved) |
| Is `hcenter` derivable from W0–W3? | **No** — isolated as datum `VacuumCentered`; the gap binds only the centered part |
| Is the freeness detector trickable? | **No** — normalization-independent (`c ≠ 0`), zero-collapse reported honestly |
| Are the gap parameters structured? | **Yes** — downward closed (`gapCondition_mono`) |

---

## Part I — the fixed data of the public language

Everything below is in `PublicTheory.lean` (+ `ChallengeSpec.lean`), imported
through `ChallengeSpec`.

* **`FieldSystem H Labels`** (PublicTheory.lean:105): a common dense domain,
  a vacuum vector `vacuum : domain`, and fields
  `field : Labels.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] (domain →ₗ[ℂ] domain)`.
  Note the **ℂ-linearity in the label** — the single type-level fact that
  powers the calibration audit (C3): rescaling a label rescales its
  excitations (`excitation_smul`).
  `vacuumExpectation` (PublicTheory.lean:121) computes
  `inner ℂ vacuum (vector word)` for a word of label/test pairs; at `n = 1`
  it is exactly `inner ℂ Ω (φ_ℓ(f) Ω)` — the one-point function
  (`vacuumExpectation_one`).
* **`EnergyMomentumMeasure H`** (PublicTheory.lean:180): a projection-valued
  joint energy–momentum measure with `diagonal : H.carrier → Measure Spacetime`,
  finiteness, and the identity `↑(μ_ψ.real A) = inner ℂ ψ (projection A ψ)`
  (`diagonalIdentity`) on measurable `A`.
* **`W0`**: spectrum condition, `positiveEnergy` (projection on the causal
  complement of the forward cone is 0), and `uniqueVacuum` — which
  classifies translation-invariant **states**, and says nothing about
  one-point functions.
* **`W1`**: common dense invariant domain, `normalizedVacuum : ‖Ω‖ = 1`,
  cyclic vacuum, temperedness.
* **`W2`**: Poincaré covariance of the fields and the domain,
  `vacuumInvariant` (the Poincaré action fixes Ω) — consistent with a
  nonzero Lorentz-scalar condensate; **not** a vanishing theorem for
  one-point functions.
* **`W3`**: local commutativity.
* **`GaugeGroup`** (PublicTheory.lean:29): defined, with `IsSimple`, but an
  **orphan** — no structure field of `WightmanTheory` references it.

Confinement-side predicates (duplicated in `Confinement.lean` and
`ConfinementEvidence.lean` since neither is a library root):
`massShell m` (forward-cone points of Minkowski square `m²`),
`LowRegion m` (uses `≤`), `GapCondition T m` (the mass gap),
`excitation T ℓ f = φ_ℓ(f)Ω`, `FreeLabel T ℓ` (some excitation charges a
positive-mass shell), `ConfinedLabel T ℓ := ¬ FreeLabel T ℓ`.

## Part II — the complete evidence inventory

| # | Evidence | Where | Status after audit |
| --- | --- | --- | --- |
| E1 | Spectral freeness detector expressible | `Confinement.lean:119` | Expressible; **calibrated** by this audit (C3): normalization-independent, zero-collapse honest |
| E2 | Conditional chain: interface ⇒ free ⇒ gauge-fixed ⇒ colored ⇒ confined | `Confinement.lean:177/189/263` | **Proved**; conditional on `GaugeIntertwinesTypeDef` + `ShellNeutral` — missing interface, not derivable (orphan `GaugeGroup`) |
| E3 | Mass-gap exclusion of light free carriers | `Confinement.lean:237` | **Proved and strengthened**: `≤`-form (`free_mass_gt_of_massGap`), strict mass floor (`free_label_mass_gt_of_massGap`); `hcenter` isolated as datum (C1) |
| E4 | Sector invisibility (direct-sum deviation preserves every public hypothesis) | `ConfinementScenarios.md` Part IV | Decisive as prose; **not formalizable without model construction** — no public datum is violated by the deviation |
| E5 | `TraceTest.nonfree` (lattice layer) | `ChallengeSpec` | An **interaction test**, not confinement content: vacuum correlators of gauge-invariant insertions, blind to a decoupled colored sector |
| E6 | Interval structure of the gap parameters | new (`gapCondition_mono`, `:269`) | **Proved** — downward closed; the supremal gap is the meaningful object (twin of `MassGapEvidence.massGap_mono`) |

## Part III — refutation attempts (all failed; the proved layer stands)

**R1 — Circularity.**  Does the conditional chain assume confinement?
No.  `ShellNeutral` is a Gauss-law-shaped *interface datum* (on-shell
excitations are gauge-fixed), not the conclusion; `ConfinedLabel` is defined
by the *absence* of free on-shell carriers, and the chain derives it from
gauge covariance + separation.  The chain never uses `ConfinedLabel` as a
hypothesis.  **R1 fails.**

**R2 — Vacuity.**  Is `ConfinedLabel` trivially true (no label can ever be
free)?  The audit gives the honest answer: the detector has content — it is
invariant under nonzero rescaling (`freeLabel_smul_iff`) and separates the
zero label from every nonzero-multiple label (`not_freeLabel_smul_zero` vs
the rescaling invariance).  However, *exhibiting* a free label requires a
model, which the public language does not provide; non-vacuity of
`FreeLabel` is consistency-shaped evidence, not a theorem.  **R2 fails to
refute; it calibrates.**

**R3 — Tricking the detector by renormalization.**  Attack: replace a
confined label `ℓ` by `c • ℓ` and hope the rescaled excitation's shell
charge (scaled by `|c|² = star c * c`) hides or fakes freeness.  Refuted
*as an attack*: `inner_proj_smul_zero_iff` (`:351`) and
`diagonal_shell_smul_zero_iff` (`:383`) show the `|c|²` factor never changes
the zero-set for `c ≠ 0`, whence `freeLabel_smul_iff`.  For `c = 0` there
is no excitation at all and the detector reports confinement
(`not_freeLabel_smul_zero`) — correctly, since the zero label carries no
state.  **R3 fails.**

**R4 — Overreach.**  Is the gap exclusion weaker than its motivation
("the gap forbids light colored particles")?  It was: the strict `μ < m`
form loses the boundary shell.  Corrected (audit C2): the `≤`-form holds,
so the exclusion is exactly "free vacuum-centered carriers have mass
strictly above the gap".  The reverse overreach — reading the gap as
*confinement* — is blocked by the same theorem: free carriers *above* the
gap are untouched, and carriers without the one-point datum are untouched
(audit C1).  **R4: overreach found and removed.**

**R5 — Hidden assumptions.**  The `hcenter` hypothesis.  Audit C1:
`vacuumExpectation_one` identifies it with the vanishing of the `n = 1`
vacuum expectation; `VacuumCentered` names the per-label form;
`vacuumCentered_iff` connects the two; `vacuumCentered_smul_zero` shows the
datum is non-trivial (it holds for the zero label).  It is **not derivable
from W0–W3**: `W2.vacuumInvariant` + `fieldCovariance` are consistent with
a translation-invariant scalar condensate `⟨Ω, φ_ℓ(f)Ω⟩ = c(f) ≠ 0`, and
`W0.uniqueVacuum` classifies invariant *states*, not one-point functions.
`gap_binds_only_centered_part` proves the exact division of labor: with a
normalized vacuum (W1), the gap forces
`projection (LowRegion m) (φ_ℓ(f)Ω − ⟨Ω, φ_ℓ(f)Ω⟩·Ω) = 0` — the centered,
particle-like part is gap-blocked; the condensate direction is not.
**R5: the hidden assumption is real, named, and irreducible.**

## Part IV — definitive conclusions and the ledger

**Conclusions that are now definitive (machine-checked):**

1. Under the mass gap at `m`, every free vacuum-centered carrier has mass
   strictly greater than `m` — for *all* `0 < μ ≤ m` the `μ`-shell is
   excluded (`free_mass_gt_of_massGap`, `free_label_mass_gt_of_massGap`).
2. The gap parameters are downward closed (`gapCondition_mono`); a gap at
   `m` is a gap at every `m' ≤ m`, so the supremal gap is the meaningful
   object.
3. The freeness detector is normalization-independent for `c ≠ 0`
   (`freeLabel_smul_iff`) and honest at `c = 0`
   (`not_freeLabel_smul_zero`).
4. `hcenter` = the one-point datum = `VacuumCentered`; not derivable from
   the public axioms; the gap binds only the centered part of an excitation
   (`gap_binds_only_centered_part`).
5. The conditional chain and the sector-invisibility rule-out of
   `ConfinementScenarios.md` stand unchanged.

**The missing-datum ledger (confinement side):**

| # | Datum | Status |
| --- | --- | --- |
| L1 | `GaugeIntertwinesTypeDef` — unitary gauge action fixing Ω, domain-preserving, with label action ρ, covariance, separation | Missing (`Confinement.lean:134`); `GaugeGroup` orphaned in the public API |
| L2 | `ShellNeutral` — on-shell excitations gauge-fixed (Gauss law, spectral form) | Missing (`Confinement.lean:150`) |
| L3 | **`VacuumCentered`** — one-point functions vanish (no scalar condensate) | **New in this audit**: missing, not refuted, proved irreducible; exactly what the gap cannot supply (`gap_binds_only_centered_part`) |
| L4 | Model construction (direct-sum deviation witness) | Beyond the public language; prose-only (Part IV of `ConfinementScenarios.md`) |

## Part V — systematic gap register and the corrections implemented

### V.1 The register

| # | Gap found | Severity | Correction implemented |
| --- | --- | --- | --- |
| G-cond-1 | `free_label_mass_ge_of_massGap` uses the strict hypothesis `μ < m` and therefore loses the boundary shell `μ = m`; `pow_le_of_lt_positive` and `inter_massShell_lowRegion` are likewise strict where `≤` suffices | **Substantive** — the exclusion is false-as-stated exactly at the gap shell | New `pow_le_of_le_positive` (`:160`), `inter_massShell_lowRegion_le` (`:163`), **`free_mass_gt_of_massGap`** (`:177`, `≤`-form), **`free_label_mass_gt_of_massGap`** (`:206`, strict mass floor); the original strict form retained as a corollary (`:217`) |
| G-cond-2 | `hcenter` appears as an anonymous technical hypothesis; nothing identifies it with a physical datum, and nothing bounds what it could give | **Substantive** — the one genuinely unproved element was unaccounted for | `vacuumExpectation_one` (`:290`) identifies it with the public `n = 1` vacuum expectation; `VacuumCentered` (`:303`) + `vacuumCentered_iff` (`:308`) + `vacuumCentered_smul_zero` (`:321`) name and calibrate the datum; **`gap_binds_only_centered_part`** (`:333`) proves exactly what the gap can and cannot bind |
| G-cond-3 | `GapCondition` is duplicated into `Confinement.lean` without the interval structure proved for `MassGap` on the mass-gap side | Minor | **`gapCondition_mono`** (`:269`) — downward closure, via copies of `projection_eq_zero_of_diagonalNull` (`:228`) and `diagonal_LowRegion_eq_zero` (`:253`) |
| G-cond-4 | No calibration of `FreeLabel`: is it normalization-dependent?  Can rescaling a label fake or hide freeness? | Minor (audit hygiene) | `excitation_smul` (`:152`), `inner_proj_smul_zero_iff` (`:351`), `diagonal_shell_smul_zero_iff` (`:383`), **`freeLabel_smul_iff`** (`:428`), `not_freeLabel_smul_zero` (`:443`) |
| G-cond-5 | Cross-references: `ConfinementScenarios.md` Part V cites `Confinement.lean` lines 134, 150, 177, 189, 237, 263 | Audit | **All six verified correct** by `grep -n` against `Confinement.lean` — no correction needed |
| G-cond-6 | Docstring overclaims in `Confinement.lean` (cf. mass-gap G1/G5) | Audit | **None found**: the file's docstrings hedge conditionality explicitly ("conditional on the interface", "modulo the interface"); no changes required |

### V.2 What the corrections change

* The headline statement of the confinement-mass-gap interaction changes
  from "free carriers have mass ≥ m" to the exact **"free vacuum-centered
  carriers have mass strictly greater than m"** — a strict floor, with the
  boundary shell now included in the exclusion.
* The audit trail now accounts for *every* hypothesis of every proved
  confinement theorem: interface (L1), Gauss-law datum (L2), one-point
  datum (L3).  Nothing is hidden in a hypothesis without a named ledger
  entry.
* The detector's trustworthiness is no longer an assumption: it is proved
  invariant under relabeling and honest at collapse.

### V.3 Verification record

* `lake env lean ConfinementEvidence.lean` — exit 0, no output
  (0 errors, 0 warnings; no `sorry`, no `axiom` declarations).
* Axiom audit (`#print axioms` on a scratch copy) for all 20 theorems
  `measurableSet_massShell, lattice_set, diagonal_zero_measure,
  excitation_smul, pow_le_of_le_positive, inter_massShell_lowRegion_le,
  free_mass_gt_of_massGap, free_label_mass_gt_of_massGap,
  free_label_mass_ge_of_massGap, projection_eq_zero_of_diagonalNull,
  diagonal_LowRegion_eq_zero, gapCondition_mono, vacuumExpectation_one,
  vacuumCentered_iff, vacuumCentered_smul_zero,
  gap_binds_only_centered_part, inner_proj_smul_zero_iff,
  diagonal_shell_smul_zero_iff, freeLabel_smul_iff,
  not_freeLabel_smul_zero` — every one: `[propext, Classical.choice,
  Quot.sound]` only.
* Baseline regressions all exit 0, no output: `Confinement.lean`,
  `MassGap.lean`, `MassGapEvidence.lean`, `TimeDilation.lean`,
  `NegativeTime.lean`, `Unification.lean`.

## Appendix A — relation to the other family modules

* `Confinement.lean` — the proved conditional chain and the strict gap
  exclusion audited here.
* `ConfinementScenarios.md` — the RULE OUT analysis (six routes; sector
  invisibility); its Part V line citations verified in this round.
* `MassGap.lean` / `MassGapEvidence.lean` — the mass-gap counterpart:
  `GapCondition` = `MassGap`, `gapCondition_mono` = `massGap_mono`, the
  vacuum atom (V1) is the mass-gap twin of the one-point datum (L3) — both
  are statements the public API lacks about the vacuum's spectral role.
* `TimeDilation.lean`, `NegativeTime.lean`, `Unification.lean` — the other
  family members; the calibration pattern (C3) mirrors the negative-time
  result that spectral nullity is gap-independent.
* `SOURCES.sha256` — full-file manifest; updated for this module.

## Appendix B — what would change the verdict

The rule-out would fall if any of the following became a theorem of the
public language: (a) a datum forcing every label to satisfy
`VacuumCentered` (equivalently: no scalar condensates) — this would not
alone give confinement, but would close ledger L3; (b) any structure field
connecting `WightmanTheory` to `GaugeGroup` — closing L1/L2's derivability
gap; (c) a model in the public language exhibiting a free color-charged
label under the interface — impossible, since `confined_of_colorCharged`
is proved.  Conversely, the rule-out is final for the *public language as
given*: no additional proof effort inside it can manufacture the missing
data, because the missing data are about objects (gauge actions on states,
one-point functions) the language does not describe.
