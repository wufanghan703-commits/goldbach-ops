# Collaboration notes (two accounts, shared artifacts)

Updated 2026-12-02 16:05 +08.

## Accounts

| account | role | used for |
| --- | --- | --- |
| `wufangsihan-bit` | machine default (gh keyring) | owns this repo, sq17 repo, gists, all pushes |
| `wufanghan703-commits` | desk identity (token `goldbach-env\.token_wufanghan703`) | goldbach desk claims/submissions, discussions |

`wufanghan703-commits` now has **write** on `wufangsihan-bit/goldbach-ops`
(invitation accepted 2026-12-02 16:04), so both identities can push here.

## Where the artifacts live

- `docs/` — state, task notes, blocker analyses (`STATE.md`, `AP840_LIMIT.md`,
  `MERTENS_BLOCKED.md`, `B13_POINT_BOTTLENECK.md`, `B13_DFI_ATTACK.md`,
  `ECPP_TOOLCHAIN.md`, …)
- `artifacts/` — kernel-checked Lean files for each project (b13, ecpp…)
- `scripts/` — watch/triage/build helpers
- `reports/`, `evidence/` — audit transcripts

## Coordination rules (m04435)

- I claim with `wufanghan703-commits`; never claim in a clone where another
  session holds a lease (desk returns `409 handle_already_active`).
- Session `9c0e17c3` works under `wufangsihan-bit`; session `14fc789b` has its
  own clones. Before touching a shared clone, check `git status` and the lease
  file (`goldbach-lease.json`) first.
- A released task (`missing_lemma`, `superseded`, …) returns to the pool
  immediately — re-check the desk before re-using its branch.
