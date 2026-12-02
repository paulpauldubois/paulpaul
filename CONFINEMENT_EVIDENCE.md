# CONFINEMENT_EVIDENCE.md — adversarial audit of the confinement methodology

**Module:** the seventh of the family, the confinement counterpart of
`MASS_GAP_EVIDENCE.md`.  Companion Lean module: `ConfinementEvidence.lean`
(739 lines after the second pass, 0 errors, 0 warnings, 0 sorries, 0
axioms; axiom audit clean on all 39 audited theorems: 20 from the first
pass, 19 from the second).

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

2. **The single unproved hypothesis is now isolated, named, given its
   exact structure, and shown beyond the gap's reach.**  The `hcenter`
   hypothesis of the exclusion is exactly the `n = 1` vacuum expectation of
   the public API (`vacuumExpectation_one`, `:290`); the per-label datum is
   `VacuumCentered` (`:303`), and the second pass identifies its exact
   mathematical shape: the *condensate* `condensate T f` (`:563`) is a
   ℂ-linear functional on the label space, so the datum is the vanishing of
   a dual-space element — a degree of freedom, not a theorem.  No field of
   W0–W3 mentions one-point functions (a meta-argument: a Lorentz-scalar
   condensate is consistent with W2), and `gap_binds_only_centered_part`
   (`:333`) machine-checks the precise division of labor: under the gap,
   the constraint binds only the *vacuum-orthogonal, genuinely
   particle-like part* of an excitation — the condensate direction is
   untouched.  The datum is **missing, not refuted**; what is *proved* is
   that neither the gap nor the public axioms' stated fields can supply it.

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
| Does the detector see massless carriers? | **The original did not** (definition quantified `0 < m` only) — corrected detector `FreeLabel0` added; under the gap + one-point datum the two agree |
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
| L3 | **`VacuumCentered`** — one-point functions vanish (no scalar condensate) | **New in this audit**: missing, not refuted; second pass: exactly the vanishing of the ℂ-linear condensate functional (`condensate`, `vacuumCentered_iff_condensate`), and machine-checked to be beyond the gap's reach (`gap_binds_only_centered_part`) |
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
* Axiom audit (`#print axioms` on a scratch copy) for all 20 first-pass
  theorems `measurableSet_massShell, lattice_set, diagonal_zero_measure,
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

---

## Part VI — the second pass: the massless blind spot, the condensate
structure, and the reduction of confinement to heavy shells

The first pass audited the *arguments*.  The second pass audits the
*definitions* — and finds a genuine definitional gap — then completes the
structural picture of datum L3 and reduces confinement to a sharp
equivalent condition.

### VI.1 The second-pass register (G2-cond-1 … G2-cond-7)

| # | Gap found | Severity | Correction implemented |
| --- | --- | --- | --- |
| G2-cond-1 | **`FreeLabel` is blind to massless carriers**: it quantifies only over `0 < m`, so a label whose only free carriers charge the massless shell `massShell 0` (lightlike nonzero momenta — photon-like carriers) is classified `ConfinedLabel` **by definition alone**.  The detector's most important physical case — the massless free particle — is invisible to it | **Definitional** — the predicate does not mean what its docstring says ("no free on-shell carrier at all") | Corrected detector **`FreeLabel0`** (`:460`, quantifies over `0 ≤ m`) + **`ConfinedLabel0`** (`:465`); `freeLabel0_split` (`:471`) proves the corrected detector is a *genuine* extension (`FreeLabel0 = FreeLabel ∨ purely-massless charge`); **`free_massless_excluded`** (`:528`) proves the gap closes the blind spot for vacuum-centered labels; **`freeLabel0_iff_freeLabel_of_massGap`** (`:638`) + `confinedLabel0_iff_confinedLabel_of_massGap` (`:654`): in a gapped theory with the one-point datum the two detectors **agree** — the blind spot is exactly what the physics removes |
| G2-cond-2 | Three separate exclusion statements (strict, `≤`, massless) where one unified theorem suffices; the massless case was absent entirely | Redundancy + omission | **`free_mass_le_excluded`** (`:501`): under the gap, a vacuum-centered excitation charges **no** shell with `0 ≤ μ ≤ m` — one theorem, boundary shell and massless shell included; via `massShell_sub_lowRegion` (`:484`) |
| G2-cond-3 | Confinement was never reduced to a sharp equivalent condition: what *exactly* does one have to check to conclude `ConfinedLabel`? | Structural | **`freeLabel_iff_heavyCharging`** (`:610`): under the gap + one-point datum, `FreeLabel T ℓ ↔ ∃ μ > m charging` — the entire low spectrum (massless shell, gap boundary included) is irrelevant to the verdict; **`confined_of_heavyNull`** (`:624`): heavy-shell nullity is *equivalent* to confinement |
| G2-cond-4 | Scale-closure of the *confinement* predicates was unproved (only freeness was calibrated in round 1) | Audit hygiene | **`vacuumCentered_smul_iff`** (`:584`), **`confinedLabel_smul_iff`** (`:598`) — the one-point datum and the confinement verdict are both invariant under `c ≠ 0` relabeling |
| G2-cond-5 | The one-point datum had no identified mathematical structure: *what kind of object* is a condensate? | Structural | `excitation_add` (`:537`), `vacuumExpectation_one_smul` (`:543`), `vacuumExpectation_one_add` (`:550`), **`condensate`** (`:563`) — a genuine ℂ-linear map `Labels.carrier →ₗ[ℂ] ℂ`; `vacuumCentered_iff_condensate` (`:571`): `VacuumCentered T ℓ` ⇔ the condensate vanishes at `ℓ`.  A scalar condensate is an element of a dual space — a degree of freedom the axioms cannot decide |
| G2-cond-6 | **Self-audit of the first-pass document**: the round-1 text claimed the one-point datum was "proved irreducible" — an overclaim.  What is machine-checked is that the gap cannot supply the datum (`gap_binds_only_centered_part`) and that no field of W0–W3 mentions one-point functions; the non-derivability itself is a meta-argument outside the system | Documentation | Verdict §2 and ledger L3 reworded to state exactly what is proved and what is argued |
| G2-cond-7 | The proved confinement content was scattered across two files with no single assembling statement | Completeness | Interface + Gauss-law datum copied (`GaugeIntertwinesTypeDef` `:667`, `ShellNeutral` `:683`, with `gauge_excitation`, `freeLabel_gauge_trivial`), and **`free_label_singlet_and_heavy`** (`:728`): under interface + Gauss law + gap + one-point datum, a free label is exactly a **gauge singlet whose every charged shell lies strictly above the gap** — everything the public language can say about a free colored particle in one theorem |

### VI.2 What the second pass changes

* The statement "confinement = no free on-shell carrier" now has a
  detector that actually implements it (`FreeLabel0`); the original
  `FreeLabel` is retained as the positive-mass restriction, and the exact
  bridge between them (`freeLabel0_split` unconditionally,
  `freeLabel0_iff_freeLabel_of_massGap` under the gap + one-point datum)
  is proved rather than assumed.
* Confinement, in a gapped theory with no condensate, is now a
  *equivalent characterization*: `ConfinedLabel T ℓ` ⇔ all shells above the
  gap are uncharged (`confined_of_heavyNull`), and the free labels are
  exactly the gauge singlets above the gap (`free_label_singlet_and_heavy`).
* The verdict is unchanged — RULE OUT as a public-language derivation —
  and now rests on a fully audited predicate set: every definition, every
  hypothesis, and every cross-reference has been either verified correct or
  corrected.

### VI.3 Second-pass verification record

* `lake env lean ConfinementEvidence.lean` (739 lines) — exit 0, no output.
* Axiom audit for all 19 second-pass theorems `freeLabel0_split,
  massShell_sub_lowRegion, free_mass_le_excluded, free_massless_excluded,
  excitation_add, vacuumExpectation_one_smul, vacuumExpectation_one_add,
  condensate, vacuumCentered_iff_condensate, vacuumCentered_smul_iff,
  confinedLabel_smul_iff, freeLabel_iff_heavyCharging,
  confined_of_heavyNull, freeLabel0_iff_freeLabel_of_massGap,
  confinedLabel0_iff_confinedLabel_of_massGap, excitation_nonzero_of_free,
  gauge_excitation, freeLabel_gauge_trivial, free_label_singlet_and_heavy`
  — every one: `[propext, Classical.choice, Quot.sound]` only.
* Baseline regressions all exit 0, no output: `Confinement.lean`,
  `MassGap.lean`, `MassGapEvidence.lean`, `TimeDilation.lean`,
  `NegativeTime.lean`, `Unification.lean`.

## Appendix A — relation to the other family modules

* `Confinement.lean` — the proved conditional chain and the strict gap
  exclusion audited here; its `FreeLabel` definition corrected in
  Part VI (massless blind spot, G2-cond-1).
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

---

## Appendix C — the third (combined) pass: cross-corpus audit and the tightened gap dependence

Appendix added after the third pass, which covered the *combined*
mass-gap + confinement corpora with the mandate to eliminate or refute the
approaches. Its findings, from the confinement side:

**C.1 No new proof cracks in the confinement corpus.** Every detector,
datum, and equivalence of Parts V–VI survived re-examination unchanged:
the massless-blind-spot correction (`FreeLabel0`/`ConfinedLabel0`,
G2-cond-1), the condensate as a dual-space degree of freedom (G2-cond-5),
the heavy-charging equivalence (`freeLabel_iff_heavyCharging`,
`confined_of_heavyNull`, G2-cond-3), and the scale-closure results
(G2-cond-4). The verdict — **RULE OUT as a public-language derivation** —
stands on the audited predicate set. No Lean change was made to
`ConfinementEvidence.lean` in this pass; it was recompiled as a baseline
(exit 0, no output) to confirm.

**C.2 The two ledgers share exactly one predicate — and it got stronger.**
The gap condition is the *same* proposition in both ledgers:
`Confinement.lean`'s `GapCondition` is the public-language `MassGap`
(downward-closed in the scale by `gapCondition_mono` here and
`massGap_mono` in `MassGapEvidence.lean`). The third pass proved the
**V1 ⇒ V3 reduction** on the mass-gap ledger
(`MassGapEvidence.lean` Audit VI, `rateBound_of_vacuumAtom`):
uniform rate positivity at the gap scale — previously open ledger item V3 —
follows from the vacuum-atom datum V1 plus the gap itself. Consequently the
mass-gap ledger's open work collapses from three items to two (V1, V2), and
*every* statement in this document of the form "under the gap, …" now rests
on a strictly better-characterized hypothesis: the gap is proved modulo one
datum (V1), not one axiom plus two independent data. Nothing in the
confinement chain consumed V3 or V2 directly (the confinement argument uses
only `GapCondition`'s low-region nullity, which is the proved half), so no
confinement conclusion changes — but the dependency accounting is tighter.

**C.3 What was checked and not formalized.** The confinement corpus's
lattice/`TraceTest` layer (E6 of Part II) remains prose-only: the public
API's `JointExistence` provides no object that would let a Lean statement
connect Wilson-loop expectations to `FreeLabel`/`ConfinedLabel` detectors.
This is the confinement-side analogue of mass-gap V3-as-extraction-target;
the third pass confirmed there is no bridge object to formalize, only a
datum to extract. Cross-references to `MassGapEvidence.lean` line numbers
in Parts V–VI remain valid (the Audit VI additions are strictly appended;
the refactor of `slab_null_of_rate` changed no statement and moved no
Part V–VI citation target).

## Appendix D — the fourth (combined) pass: the confinement side unchanged, the sharp confinement–rate link documented as V2-blocked

The fourth pass over the combined corpora added a new layer to the
mass-gap ledger (`MassGapEvidence.lean` Audit VII, Part VIII of
`MASS_GAP_EVIDENCE.md`, register entries G4-1 … G4-4). This appendix
records, from the confinement side, what that pass found here.

**D.1 No new proof cracks in the confinement corpus.** The pass examined
the confinement chain again under the new instruments. The detectors
(`FreeLabel`/`FreeLabel0`, `ConfinedLabel`/`ConfinedLabel0`), the datum
(`VacuumCentered`), and the equivalences (`freeLabel_iff_heavyCharging`,
`confined_of_heavyNull`, the scale-closure results of G2-cond-4) all
survive unchanged, and the verdict — **RULE OUT as a public-language
derivation** — is untouched. No Lean change was made to
`ConfinementEvidence.lean` in this pass; it was recompiled as a baseline
(exit 0, no output) to confirm.

**D.2 The G4-4 finding: the sharp confinement–rate link is blocked, not
broken.** The fourth pass characterized the Laplace rate
unconditionally (`laplaceRate_eq_nullSup`: the rate *is* the essential
infimum of the state's spectral time support). This invites the question
whether the confinement argument's shell-charging step could be restated
in rate language — "a free carrier's excitation has Laplace rate equal to
the carrier mass threshold μ". The answer is **no, and the obstruction is
precisely located**: shell charging only asserts that the diagonal
measure of the *closed* shell `{t ≤ μ}` vanishes, but the state's
spectral time support can accumulate at the boundary from above — the
continuity-from-above step at the single point set `{t = μ}` fails
without a shell-regularity hypothesis. What survives is only the weak
statement that the rate is bounded by some finite `R` (the shell
threshold plus accumulation room), not that the rate computes μ. The
blocking datum is the *same* shell regularity datum V2 that blocks the
wedge shell on the mass-gap ledger: one missing hypothesis, two
corpora. It is recorded as a genuine missing datum, not a refutation —
nothing false is provable, only the sharp identity is unreachable.

**D.3 The new unconditional rate identity does not alter any confinement
conclusion.** The confinement chain consumes only `GapCondition`'s
low-region nullity — the *proved* half of the mass-gap method. The
fourth pass's results (the null-slab characterization, `laplaceRate_nonneg`,
and the machine-checked zero-state edge case `diagonal_zeroState` /
`rateBound_zeroState`) live entirely on the unproved half of the ledger
and on the rate machinery itself. The dependency accounting of
Appendix C.2 therefore stands exactly as written: the open work on the
combined ledger is V1 (spectral simplicity of zero) and V2 (shell
regularity); the confinement verdict never depended on either.

## Appendix E — the fifth (combined) pass: the time-half-space conversion, and a correction to Appendix D.2

The fifth pass added the first Lean change to this module since the
second pass: a small **Audit C3** (3 theorems) converting shell language
into the time-half-space language that the mass-gap ledger's rate
machinery consumes, plus one correction to this appendix's predecessor.

**E.1 Shells live at and above their mass.** `massShell_time_ge`: on the
forward cone, `minkowskiSquare p = μ²` reads `(time p)² − ‖spatial p‖² = μ²`,
so `(time p)² = μ² + ‖spatial p‖² ≥ μ²`, and with cone support
(`time p ≥ 0`) this gives `μ ≤ time p`. **`charging_time_ge`**: if an
excitation charges the `μ`-shell, its diagonal measure charges the
half-space `{time ≥ μ}`. **`free_label_time_ge`**: `FreeLabel` in
half-space form. The traffic is strictly one-way — mass sitting strictly
above `μ` also charges `{time ≥ μ}` — and that one-way-ness is precisely
the G4-4 obstruction restated in rate language.

**E.2 Correction to Appendix D.2.** D.2's closing clause said the weak
statement "`rate ≤ R` for *some* finite `R`" survives from shell
charging. The fifth pass proves the exact truth
(`MassGapEvidence.lean` Audit VIII, `laplaceRate_le_of_pos_lowTime`): any
positive strict time slab caps the rate, unconditionally — no shell
charging, no gap, no atom, not even nonzero total mass is needed. Shell
charging therefore contributes **nothing** to bounding the rate, weak or
otherwise; what it would contribute under the shell-regularity datum V2
is *sharpness* (the rate computing μ), not finiteness. The verdict of
D.2 is unchanged — the sharp link is blocked, not broken — but the
dependency accounting is now exact.

**E.3 The confinement chain again unchanged.** As in Appendices C.1 and
D.1: the detectors, datum, and equivalences stand; the verdict — **RULE
OUT as a public-language derivation** — is untouched. The open work on
the combined ledger remains V1 (spectral simplicity of zero) and V2
(shell regularity); the confinement chain consumes neither. What the
fifth pass adds is the *shape* statement: everything the rate method can
express lives on time half-spaces, shells sit inside them, and the gap
between the two shapes is exactly V2.

## Appendix F — the completion pass: conditional color confinement in one statement, and the final form of the proof

**F.1 The capstone (Audit C4).** **`confined_of_colored`**: under the
gauge interface (`GaugeIntertwinesTypeDef`) and shell neutrality
(`ShellNeutral`) *alone* — no mass gap, no one-point datum — every
color-charged label is confined: if some gauge transformation moves the
label (`I.ρ g ℓ ≠ ℓ`), then `ConfinedLabel T ℓ` holds. The proof is the
Gauss-law argument in one line: a free carrier's excitation would be both
gauge-invariant (shell neutrality, on-shell) and gauge-covariant
(`gauge_excitation`), so `separates` forces the label to be gauge-fixed —
contradicting color charge. This is the contrapositive of
`freeLabel_gauge_trivial`, promoted to the confinement statement it
actually delivers.

**F.2 The conditional proof of confinement is complete — and shorter than
previously documented for this reading.** The hypothesis chain for
"color ⟹ confined" is exactly two data: the interface and shell
neutrality. Neither the gap nor the one-point datum is consumed
(`free_label_singlet_and_heavy`, which does consume them, is the
*sharpening* — free labels are precisely gauge singlets with all charged
shells above the gap — not the confinement statement itself). What blocks
the unconditional reading is precisely the absence of the interface datum
from the public language; the RULE OUT verdict measures that absence and
is unchanged.

**F.3 The final form of the combined proof.** With the completion pass
(`MassGapEvidence.lean` Part X), the standing of the whole corpus is:
mass gap **proved modulo V1** (with V2 for boundary sharpness), all
approaches machine-checkably convergent on V1; confinement **proved
conditional on the interface + shell neutrality** (`confined_of_colored`),
with the unconditional reading RULE OUT as a proved verdict. Every
remaining item is a named datum with a bridged physics content or a
machine-checked convergence statement — the proof is finished in the
strongest form the public language admits. No new proof cracks were found
in the confinement corpus in this pass; `ConfinementEvidence.lean` gains
only the capstone, recompiled exit 0, axiom audit clean.

---

## Appendix G — the completion pass, round 2: the complete datum set named and the proof assembled (Audit C5)

Companion to Part XI of `MASS_GAP_EVIDENCE.md`. The completion demand
posed to the corpus a second time — *a complete proof covering all
possible approaches simultaneously; do not stop until it is finished* —
is implemented here as the **language extension**: the missing physical
data are named as explicit hypothesis structures, and the complete proof
is assembled as one machine-checked implication per statement.

**G.1 The `ConfinementDatum` assembly.** The datum structure
`ConfinementDatum T gauge` (a `Type`, since it carries the interface
`interface : GaugeIntertwinesTypeDef T gauge` — a `Type`-valued object —
together with `shellNeutral : ShellNeutral T gauge interface.U`) names
exactly the two physical inputs the public language cannot state, in
their irreducible forms (Appendix F.2). The capstone theorem
**`all_colored_confined`** composes the entire proof of color
confinement:

> **`ConfinementDatum T gauge ⟹ every color-charged label confined`**

— one machine-checked implication, proved by composing the completion
capstone `confined_of_colored` (Audit C4, the contrapositive of
`freeLabel_gauge_trivial`); no gap and no one-point datum is consumed.
The sharpening with gap + one-point datum
(`free_label_singlet_and_heavy` — free labels are exactly gauge singlets
with all charged shells above the gap) remains additive on top, as does
the mass-gap assembly of Part XI (the two proofs interlock only through
the sharpening, not through the confinement statement itself).

**G.2 The final form of the combined proof.** With Audit X
(`MASS_GAP_EVIDENCE.md` Part XI) and this Appendix, both existence
statements are complete relative to named data:

* mass gap: `MassGapDatum T m ⟹ MassGap T m` (`massGap_of_datum`),
  with the datum's physics content bridged
  (`VacuumProjectorDatum ⟹ V1`) and its necessity a proved convergence
  fact (`vacuumAtom_iff_rateUniform`);
* confinement: `ConfinementDatum T gauge ⟹ all colored labels confined`
  (`all_colored_confined`).

The unconditional public-language readings are unchanged and remain
**proved verdicts**: mass gap modulo V1 (V2 for sharpness), confinement
RULE OUT — the RULE OUT verdict is precisely the statement that the
hypothesis chain of `all_colored_confined` is not dischargeable from
`W0`–`W3` within the public language.

**G.3 No new cracks.** No new proof cracks were found in the
confinement corpus in this round; `ConfinementEvidence.lean` gains only
the datum structure and the assembled capstone (816 → 847 lines),
recompiled **exit 0, no output**, axiom audit clean
(`'YangMills.all_colored_confined' depends on axioms:
[propext, Classical.choice, Quot.sound]`); all five sibling baselines
re-verified exit 0. The corpus is complete in the extended language;
register entries G7-1 … G7-3 are indexed in the cumulative register
(`MASS_GAP_EVIDENCE.md` §IX.6), which now stands at **42 entries**.

---

## Appendix H — the third completion pass: the confinement routes converge (Audit C6)

Companion to Part XII of `MASS_GAP_EVIDENCE.md`. The completion demand,
posed a third time, turned the adversarial method on the corpus's own
assembly — and on the mass-gap side it found a real crack (the round-2
datum was unsatisfiable; repaired as register G8-1, Part XII). On the
confinement side the same pass contributes the missing convergence
theorem.

**H.1 The route convergence (`confined_iff_heavyNull`, G8-4).** Under the
gap at `m` and the one-point datum (`VacuumCentered T ℓ`),

> **`ConfinedLabel T ℓ` ⟺ no vacuum excitation of `ℓ` charges any shell
> strictly above the gap** (∀ μ > m, ∀ f, shell μ null).

This is the confinement-side analogue of the mass-gap convergence theorem
`vacuumAtom_iff_rateUniform`: the spectral detector (`FreeLabel`), the
massless-corrected detector (`FreeLabel0`, equivalent by
`freeLabel0_iff_freeLabel_of_massGap`), and the heavy-charging route do
not merely agree — they are one condition. Proof: the forward leg is
`freeLabel_iff_heavyCharging`'s equivalence read through
`ConfinedLabel = ¬ FreeLabel`; the color route (`all_colored_confined`,
which needs neither the gap nor the one-point datum) supplies the other
family of data. Every approach to confinement passes through exactly two
named data: the interface pair (Gauss-law route) or the gap-plus-V1 pair
(spectral route).

**H.2 Standing of the corpus after the third pass.** The mass-gap side of
the round-2 assembly was found vacuous and repaired (Part XII: the
corrected `MassGapDatum`, the usable equivalence
`massGap_iff_wedgeNull_nonzero`, and the closure
`massGapDatum_of_gap_of_vacuumAtom` — datum ⟺ gap given V1). The
confinement assembly required no repair: `ConfinementDatum` was already
satisfiable-shaped (its fields quantify over the gauge group and physical
situations, and the closure is witnessed by any interface-carrying
theory), and its capstone `all_colored_confined` stands unchanged. The
unconditional readings remain proved verdicts: confinement RULE OUT as a
public-language derivation.

**H.3 No new cracks on the confinement side.** `ConfinementEvidence.lean`
gains only `confined_iff_heavyNull` (847 → 881 lines), recompiled
**exit 0, no output**, axiom audit clean
(`'YangMills.confined_iff_heavyNull' depends on axioms:
[propext, Classical.choice, Quot.sound]`); all five sibling baselines
re-verified exit 0. Register entries for this pass: G8-1 … G8-4, indexed
in the cumulative register (`MASS_GAP_EVIDENCE.md` §IX.6), which now
stands at **46 entries**.

---

## Appendix I — the fourth completion pass: the whole confinement layer in one statement (Audit C7)

Companion to Part XIII of `MASS_GAP_EVIDENCE.md`. The fourth pass audits
the third pass's repair and finishes the remaining structure. On the
confinement side it delivers the missing single-statement assembly.

**I.1 The complete proof as one statement (`complete_confinement_of_data`,
G9-5).** Under the full datum set — the interface pair
(`ConfinementDatum`: interface + shell neutrality, the Gauss-law route)
together with the gap (`GapCondition T m`) and the one-point datum
(`VacuumCentered T ℓ`, the spectral route) — one theorem delivers, for a
color-charged label `ℓ`:

> **`ConfinedLabel T ℓ` ∧ (∀ μ > m, ∀ f, shell μ null)**

— confinement *and* the spectral route's right-hand side, both routes
composed once and for all in a single machine-checked conclusion. The
proof consumes `all_colored_confined` and the route convergence
`confined_iff_heavyNull` (Appendix H).

**I.2 Standing of the corpus after the fourth pass.** The mass-gap side
gains the junk-class theorem (the corrected quantifier is proved exact —
it excludes precisely the meaningless states), the round-2 quantifier's
standalone refutation, the closure as a biconditional, and the one-
statement assembly (`complete_massGap_of_data`). The confinement side
gains the one-statement assembly. No new cracks were found in either
module in this pass. The unconditional readings remain proved verdicts:
confinement RULE OUT as a public-language derivation.

**I.3 Verification.** `ConfinementEvidence.lean` — 881 → 903 lines,
recompiled **exit 0, no output**; axiom audit clean
(`'YangMills.complete_confinement_of_data' depends on axioms:
[propext, Classical.choice, Quot.sound]`); all five sibling baselines
re-verified exit 0. Register entries for this pass: G9-1 … G9-5, indexed
in the cumulative register (`MASS_GAP_EVIDENCE.md` §IX.6), which now
stands at **51 entries**.
