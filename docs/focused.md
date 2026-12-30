# Focused upstream replay

Use the **Focused upstream HOL replay** GitHub Actions workflow for a small set of Lean fixtures. Enter exact repository-relative paths, one per line. For example:

    tests/elab/grind_15867.lean
    doc/examples/Certora2022/ex1.lean

The workflow audits the checked out Lean source inventory, verifies every requested path is an exact inventory entry with theorem candidates, then replays each fixture independently using the pinned Lean 4.37.1 and Isabelle2025-2 binaries. The Lean sources always come from the pinned upstream commit; the workflow does not accept a source ref.

Each run uploads the full audited inventory plus `fixture.json`, survey results, generated theories, Isabelle session logs, runner output, and a summary of source and oracle validation per fixture. The original inventory and `build/survey` are left intact; each fixture runs in its own temporary work directory with the full inventory, so generated `SurveyN` names keep their global candidate indices. Partial results fail validation but remain available in the artifact. Up to 10 paths are accepted per dispatch.
