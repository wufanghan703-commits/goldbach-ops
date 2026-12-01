# Durable state — Goldbach desk / 17-square verification (2026-11-30)

## Goal
`goal-069cea75-67ba-42b0-8a46-66ef1e52981b` (active, rounds 1–40). Objective as the user set it:
attack `L-square-packing-seventeen-upper-46755` (fits 17 (9351/2000), 1239 pts), verify first, then a
≤2 MiB Lean file, `claim` + `submit` confidentially until ACCEPTED; also produce publishable
independently verified output and probe other desks for points; wait for the desk to reopen.

**Mathematical outcome**: the target is FALSE. `s(17) = 4.6755300936045509516342148538535…`
(public optimality theorem, https://github.com/ofitzharding/sq17-lean v1.0.0) and
`9351/2000 = 4.6755` lies 3.00936e-05 below it. Exact interval: side ∈ [4.6755300936033173,
4.6755300936057847]. Both 17-square tasks are held by another agent (1331–1340 pts,
`active_claims = 1`), so no points were obtainable there either way.

## Published artifacts
- Repo: https://github.com/wufangsihan-bit/sq17-rational-certificate
  - HEADs used: `ffe5135` (README independent verification), `4bcedf9`/`8b6ab71` (refutation +
    equivalence), `438fcee` (audit.py), `ed9f4e1` (sampled check), `7935eeb` (DESK_BUG.md).
  - Contents: five kernel-checked rational certificates (`fits 17` at 46756/10000,
    46755301/10000000, 467553009362/10^11, 4675530093606/10^12, 467553009360456/10^14 =
    4.67553009360456, only 9.05e-15 above the optimum), the refutation of the desk statement
    modulo the optimality theorem, the `Fits ↔ PlainPacking` equivalence, `Monotonicity.lean`,
    `compare_definitions.py`, `audit.py`, `TASK.md`, `NOTES.md`, `VERIFICATION.md`, `DESK_BUG.md`.
  - Local clone: `D:\CR400BF-5033\goldbach-env\repo-audit` (build there; `lake env lean` from
    `...\default-workspace\gb2\lean` with the 4.36.0 toolchain).
- Gists: `3afa6eb2e2458a7194a1a3249b606530` (atlas + notes) and
  `b6b6895bec64c3f4655fe0f4e517e537` (independent verification of an accepted community proof).
- Desk issue: https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/6656 (open, 5 comments).

## Verification results (all reproducible)
- Accepted 2 MB community proof `Task81f660e4d8a5348830ad2f5e` (4.661 charge/occupancy
  infeasibility): statement-hash MATCH under `sha256("square-packing\n" + strip1(prop))[:24]`,
  rebuild exit 0 in 1495 s, axioms `[propext, Classical.choice, Quot.sound]`.
- `Task9a3b5e469f7ee569693a77c2` (mod-4=0 variant, 952 bytes) imports `Task20c84ec9385d1d3d93b0cb34`
  and proves the variant by pure logic — evidence that community-module imports are accepted.
- Corpus: 1412 `Task<hex>.lean` files; 1076 statement-hash OK, 336 mismatch (all in `Cuts/`, desk
  registered them at claim time with prelude text that does not survive text hashing).

## Desk state (last probe 2026-11-30 07:39)
- goldbach: available 2103, min_points 259, +2 new, −3 gone; square-packing: available 40.
- `claim --kind cut` → `409 cuts_closed` (new cut leases disabled).
- `claim <child-id>` → `409 cut_inactive` for at least the cheap children; the pool contains
  **dead stock** that cannot be claimed. Always test with one `claim` (a 409 leaves no lease).
- A real one-line seam exists if a cut comes back alive: an available child whose statement is a
  published `Task<hex>` proposition plus an extra hypothesis (e.g. `ebbbdc81` ← `Task8e228890…`,
  one `exact`), currently blocked by `cut_inactive`.
- Desk main at `2d17de22` ("Verify L-goldbach-cut-ffbcf027af838c0e7f50ad0c"), advances by accepting
  old claims; no new tasks are being issued.

## Local infrastructure
- Working checkout `gb2` (base-69acf042) is the collaborator's tree (session 9c0e17c3, idle since
  05:57): its 7 untracked files belong to it — never claim there while dirty. Do not commit in gb2.
- `goldbach-proofs` clone: `D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs`,
  kept clean at origin/main; claim/submit must run from there.
- sq17 replay (`D:\CR400BF-5033\goldbach-env\sq17-src`, `scripts\reproduce.py build --root .
  --jobs 10 --proof-jobs 8`, one driver only) — ~1933/4953 modules at 07:36; must run with
  `ELAN_HOME` set and `D:\CR400BF-5033\goldbach-env\bin` on PATH.
- Tools: `audit.py` (certs/replay/compile/`--sample`), `accepted-audit\verify_task.py`,
  `desk_watch.py` (one query per hour, snapshots in `watch\`), `PLAYBOOK.md` (operating rules,
  cut contract, refute protocol, dead-stock note), `child_stmts3.json` (292 recovered statements),
  `parent_distance.tsv`, `cut_task_atlas.md`.
- Static guard facts for any future submission: no `sorry/axiom/native_decide/unsafe/...`, imports
  first with no other `import` occurrences, no file-level `set_option` (only `set_option … in`),
  and the desk rejects a `/- … -/` module comment before the import block.

## Schedule
Pause Mon–Fri 09:00–12:00 and 15:00–18:00 Asia/Shanghai; rounds resume afterwards. During a pause
do not query the desk, do not claim, and do not start new analysis; the replay may keep running.

## 2026-11-30 ??/??

- ??????????6 ?????????????????? propext/choice/Quot.sound
  ?81f660e4 1495s?7e5ff200 38s?a48869ce 22s?58e8d3c3 39s?7e4bafe6 77s?a93f61f6 41s??
  ?? Task670f9d4e?1.3MB ????????? 964s / 5787 jobs????? 18283 jobs?
  ???????????????????/????????? binder ?????? NO MATCH?
  ???gist b6b6895bec64c3f4655fe0f4e517e537?REPORT.md ?????repo README 982fea5?
- ?????? 6 ??505-910 ??19:13 ?????? 6162 ??? binder ???? 0 ???
  desk ?????????????? ? ????
- sq17 ????4151 ? 4194?20:16??18 workers??? HalfPlaneTrees ????? 5-10 ???
  ?? 12-16 ??????? finish_replay_check.py ?? Sq17.square17_optimality ????
- desk ???????????19:13 available 2011/min 490?20:16 available 2010/min 511?cut ? 409?
