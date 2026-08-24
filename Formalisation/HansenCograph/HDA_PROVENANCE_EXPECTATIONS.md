# Provenance-audit expectations after the HDA rebuild

Status: this began as a pre-elaboration test oracle.  The listed narrow run
has now completed successfully; its actual axiom result is recorded in
`PROVENANCE_AUDIT.md`.  The declaration list remains the audit boundary, not
the certification itself.

## Required command and capture boundary

Run only after the endpoint rebuild and all three HDA module builds are
terminal:

```text
lake env lean Formalisation/HansenCograph/ProvenanceAudit.lean
```

The literal terminal output of every `#print axioms` command in that module is
the certificate.  Do not replace it with a source scan, successful import, or
the earlier stale-olean output.

## Expected declarations

`ProvenanceAudit.lean` currently prints these declarations, in order:

1. `audit_isCograph_of_thresholdGraph`
2. `audit_isCograph_of_thresholdStandard`
3. `qCoeff_sumFinset`
4. `qCoeff_joinFinset`
5. `cotree_hasStabAntiblocker_both`
6. `hasStabAntiblocker_of_cograph`
7. `mem_stab_compl_iff_antiblockerCondition_of_hasStabAntiblocker`
8. `hansen_polar_eq_image_of_hasStabAntiblocker`
9. `polar_volume_toReal_of_hasStabAntiblocker`
10. `mahlerRho_hansen_eq_graphRho_of_hasStabAntiblocker`
11. `mahlerRho_hansen_eq_graphRho_of_cograph`
12. `graphRho_compl`
13. `graphRho_mul_le_sum`
14. `Cotree.graphRho_ge_one`
15. `cograph_graphRho_ge_one`
16. `hansen_cograph_mahler'`
17. `hansen_cograph_mahler_eq_one_of_thresholdStandard`
18. `_root_.hansen_cograph_mahler`
19. `_root_.hansen_cograph_mahler_eq_one_iff_threshold`
20. `_root_.hansen_cograph_mahler_eq_one_iff_thresholdStandard`

The first two are independent witness-transport checks.  Items 3--4 are the
operation-kernel dependencies.  Items 5--11 are the cotree antiblocker and
geometric bridge.  Items 12--16 are the cotree graph-ratio route.  Items
17--20 are the advertised equality and public-solution endpoints.

## Acceptance criterion

For every printed declaration:

* the command must elaborate successfully against the freshly built endpoint
  chain;
* the output must contain no `sorryAx` and no project-defined axiom;
* the only acceptable foundational axioms are a subset of
  `propext`, `Classical.choice`, and `Quot.sound`.

The expected normal form is the familiar list

```text
[propext, Classical.choice, Quot.sound]
```

for the noncomputable finite/measure-theoretic declarations.  A smaller
subset is also kernel-clean; record the actual list rather than forcing this
expectation.  Any missing declaration means the relevant `.olean` is stale or
the source chain did not build in the required order, not that a provenance
claim has been established.

## Source-chain cross-check

The current source dependencies are explicit:

```text
Solution.hansen_cograph_mahler
  -> Hansen.mahlerRho_hansen_eq_graphRho_of_cograph
     -> mahlerRho_hansen_eq_graphRho_of_hasStabAntiblocker
        -> polar_volume_toReal_of_hasStabAntiblocker
           -> hansen_polar_eq_image_of_hasStabAntiblocker
              -> mem_stab_compl_iff_antiblockerCondition_of_hasStabAntiblocker
     -> hasStabAntiblocker_of_cograph
        -> cotree_hasStabAntiblocker_both
  -> cograph_graphRho_ge_one
     -> Cotree.graphRho_ge_one
        -> graphRho_compl, graphRho_mul_le_sum
```

The standard-threshold equality endpoint additionally uses
`threshold_cotree_iff_standard`; the audit theorem expands the cograph witness
transport rather than trusting the convenience wrappers.

## Follow-up commit contents

Once all narrow builds and the provenance run are clean, make one new commit
on top of `1cec768` containing only:

* `HDA_COMPILE_REPAIR_MAP.md` and this expectation note;
* any source repairs to `HDADelete.lean`, `HDAFinite.lean`, and
  `HDARecurrence.lean` required by their narrow elaboration;
* a factual update to `PROVENANCE_AUDIT.md` recording the successful command
  and actual axiom lists, if that update is made;
* no transient `mathlib_stronglymeasurable_rebuild.*.log` files and no central
  ledger/index edits.

Before committing, inspect the staged diff and verify that it does not amend
or rewrite `1cec768`.  The commit message should state that the HDA modules
were narrowly elaborated and the provenance output was captured; it must not
claim the coupled HDA inequality or tensor recurrence unless that theorem has
also been separately elaborated.
