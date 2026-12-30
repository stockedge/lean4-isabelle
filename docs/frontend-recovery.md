# Frontend error recovery experiment

`frontend-recovery.mjs` runs Lean 4.37.1's frontend on the original fixture bytes. Its Bridge mode keeps the frontend's final command environment even when the file has diagnostics; it writes `frontendHasErrors`, environment availability, and source byte count separately from the translated theory. For upstream fixtures, the runner compares the working bytes with the blob at the pinned Git commit, then hashes the input copy before and after Lean runs. It does not remove commands, rewrite declarations, or silence diagnostics.

The report keeps file failure visible. It lists parser candidates, guarded diagnostics, unreachable declarations after `#exit`, same-line ambiguity, Lean `SOURCE` / `REJECT` / `PROGRAM` / `UNMAPPED` records, and per-line accounting. A named declaration can receive credit only when its original source line maps exactly once, its generated Isabelle lemma has the explicit no-oracle guard, and Isabelle builds the theory with `quick_and_dirty=false`. A missing, rejected, program, ambiguous, unguarded, or otherwise unmatched declaration stays unverified. File status is never changed to fully checked.

`tests/elab_fail/` is excluded as the official negative suite. `tests/server_interactive/` is marked as requiring its interactive harness and is not launched. Anonymous `example` declarations remain excluded because renaming them changes later elaboration contexts.

Run the pinned manual workflow with **Actions → Frontend error recovery experiment → Run workflow**. It includes a regression fixture with a shadowing definition, an intentional theorem error, and a later theorem that uses the original context. The workflow requires that the frontend still reports an error, preserves a final environment, and independently validates at least one later theorem. It also inventories `bitvec.lean` and the three `idSuggest*` fixtures. Results and failure logs are uploaded as an artifact; no coverage report is merged into the regular survey.

This workflow is experimental. Until a run passes, it provides no verified-declaration total.
