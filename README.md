# Goldbach desk workbench — network-first restore kit

Everything important that was produced locally lives here, so a fresh machine can restore the whole
working environment **from the network only**. Local disk is treated as compute scratch.

## What is here

| path | contents |
|---|---|
| `docs/` | `PLAYBOOK.md` (desk protocol, claim/submit/release rules), `STATE.md` (current state), `TASK.md` (frozen statements of the two 17-square tasks, verbatim), `DESK_BUG.md` (the false-constant report), `NOTES.md`, `VERIFICATION.md`, `CERT_REPO_README.md` |
| `reports/` | `accepted-audit_REPORT.md` (independent rebuilds of community acceptances), `cut_task_atlas.md` (desk task → published-module map), `parent_distance.tsv` (how far each parent is from proof), `child_stmts3.json` (292 recovered child statements), `task_statement_audit.json` (1,412 published files text-hash audit) |
| `evidence/` | `Square17Optimality.log` (upstream driver output ending in `REPRODUCTION_ACCEPTED`), `axioms_sq17_local.txt` (local `#print axioms`: 3 standard + 13,343 `native_decide`, 0 unexpected), `build_final.out` |
| `scripts/` | desk probe (`desk_watch.py`), statement recovery/audit, weakening scan, cut splitter (`_cutgenB.py`), certificate generators and `audit.py`, `verify_task.py`, `compare_definitions.py` |
| `artifacts/` | ultra certificate JSON and the 295 KB `SquarePackingUltra.lean` |
| `bootstrap/` | `bootstrap.ps1`, `bootstrap.sh` — install Lean 4.36.0 + Mathlib cache + Python deps and clone the repos |

## Restore (Windows)

```powershell
# 1) toolchain (network)
iwr https://elan.lean-lang.org/elan-init.ps1 -UseBasicParsing | iex
$env:ELAN_HOME = "$env:USERPROFILE\.elan"
$env:PATH = "$env:ELAN_HOME\bin;" + $env:PATH
elan toolchain install leanprover/lean4:v4.36.0

# 2) desk repo + pinned Mathlib cache
git -c core.autocrlf=false -c core.eol=lf clone --depth 1 https://github.com/CGandGameEngineLearner/goldbach-proofs.git
cd goldbach-proofs/lean; lake exe cache get; cd ../..

# 3) python deps used by the tooling
python -m pip install zstandard scipy

# 4) certificates + audit
git clone https://github.com/wufangsihan-bit/sq17-rational-certificate.git
cd sq17-rational-certificate; python audit.py --sample 40 --replay
```

On Linux/macOS use `bash bootstrap/bootstrap.sh`.

## Network index

* certificates + refutation: https://github.com/wufangsihan-bit/sq17-rational-certificate
* accepted-proof audit: https://gist.github.com/wufangsihan-bit/b6b6895bec64c3f4655fe0f4e517e537
* desk atlas / notes: https://gist.github.com/wufangsihan-bit/3afa6eb2e2458a7194a1a3249b606530
* audit of 17 accepted cut proofs: https://gist.github.com/wufangsihan-bit/9fa35e2d3bec4bb560a36210d6f06fc0
* desk issue about the false 4.6755 constant: https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/6656

## Regenerating derived data

`child_stmts3.json` and `task_statement_audit.json` are derived; regenerate with
`scripts/_recover_children3.py` and `scripts/task_statement_audit.py` against a fresh `goldbach-proofs`
checkout (the id convention is `sha256("<desk-slug>\n" + strip_one_outer_paren(theorem proposition))[:24]`).
