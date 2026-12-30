# Focused upstream replay

Use the **Focused upstream HOL replay** GitHub Actions workflow for a small set of Lean fixtures. Enter exact repository-relative paths, one per line. For example:

    tests/elab/grind_nat.lean
    doc/examples/Certora2022/ex1.lean

The workflow audits the checked out Lean source inventory, verifies every requested path is an exact inventory entry with theorem candidates, then replays each fixture independently using the pinned Lean 4.37.1 and Isabelle2025-2 binaries. The Lean sources always come from the pinned upstream commit; the workflow does not accept a source ref.

Each run uploads `fixture.json`, the survey results, generated theories, session logs, runner output, and an oracle-validation log per fixture. The existing survey proof and Isabelle replay checks run for every fixture. A failed or partial replay still uploads its artifacts. Up to 10 paths are accepted per dispatch.
