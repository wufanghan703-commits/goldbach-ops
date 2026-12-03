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

## 防封号规则（2026-12-03 起强制，所有会话/所有 agent 必须严格执行）

1. **攒批推送**：同一目的的多处改动合并成一次提交、一次推送；禁止"改一行推一次"。
2. **写操作串行**：同一时刻只做一个写操作（建分支/提交/推送/开 PR/上传 release），确认完成后再做下一件；不并发、不批量写。
3. **少调 gh、不轮询**：需要时才调用 `gh`；禁止 `gh run list/watch` 等轮询循环；CI 结果由人查或隔足够久查一次。
4. **出问题就停**：任何写操作失败（401/403/404/409/422/5xx/网络重置）立即停止，记录**原始报错**交人判断；禁止自动重试、降级重试、换 token/换代理/换参数重试，禁止绕过校验或静态守卫。
5. **提交身份唯一**：只用 `wufanghan703-commits <363355462+wufanghan703-commits@users.noreply.github.com>`；旧账号 `wufangsihan-bit` 已封号，不得再出现在任何提交或认证流程里。
6. **不做空真命题**：领取前先做空真检测（平台 issue #7254/#7275 正在清理），命中即跳过。
7. **提交保密**：平台一律走 `python tools/goldbach.py submit` 保密直传；不得提前推公开分支或开 PR。
8. **网络与 git**：统一走本机代理 `http://127.0.0.1:7897`；git 走 `leanenv.ps1` / `git-safe.cmd`（清掉注入的坏 `GIT_CONFIG_*`），并保持 `GIT_CONFIG_COUNT=0`。
