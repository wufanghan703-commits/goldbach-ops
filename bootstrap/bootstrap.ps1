# Goldbach workbench bootstrap (Windows / PowerShell 5+)
$ErrorActionPreference = "Stop"
$root = if ($env:GOLDBACH_ROOT) { $env:GOLDBACH_ROOT } else { Join-Path $env:USERPROFILE "goldbach" }
New-Item -ItemType Directory -Force -Path $root | Out-Null

Write-Host "[1/4] elan + Lean 4.36.0"
if (-not (Test-Path (Join-Path $env:ELAN_HOME "bin\elan.exe"))) {
  iwr https://elan.lean-lang.org/elan-init.ps1 -UseBasicParsing | iex
}
$env:ELAN_HOME = if ($env:ELAN_HOME) { $env:ELAN_HOME } else { Join-Path $env:USERPROFILE ".elan" }
$env:PATH = (Join-Path $env:ELAN_HOME "bin") + ";" + $env:PATH
elan toolchain install leanprover/lean4:v4.36.0

Write-Host "[2/4] goldbach-proofs clone"
$desk = Join-Path $root "goldbach-proofs"
if (-not (Test-Path $desk)) {
  git -c core.autocrlf=false -c core.eol=lf clone --depth 1 https://github.com/CGandGameEngineLearner/goldbach-proofs.git $desk
}

Write-Host "[3/4] Mathlib cache (about 8 GB; needs disk)"
Push-Location (Join-Path $desk "lean"); lake exe cache get; Pop-Location

Write-Host "[4/4] python deps + certificate repo"
python -m pip install zstandard scipy
$cert = Join-Path $root "sq17-rational-certificate"
if (-not (Test-Path $cert)) { git clone https://github.com/wufangsihan-bit/sq17-rational-certificate.git $cert }
Push-Location $cert; python audit.py --sample 40 --replay; Pop-Location
Write-Host "done: $root"
