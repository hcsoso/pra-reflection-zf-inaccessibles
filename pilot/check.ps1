param([Parameter(Mandatory)][string]$Source)
$ErrorActionPreference = 'Stop'
$rev = git -C $Source rev-parse HEAD
if ($rev -ne '1d45c4fd3bce7ffe2f2a9b33bb6b14c6def1ff77') { throw 'Wrong PRA-Prover revision' }
$file = 'PRAProver/Metatheory/PRA/Defs.lean'
git -C $Source diff --quiet HEAD -- $file lean-toolchain
if ($LASTEXITCODE -ne 0) { throw 'Modified PRA definitions or toolchain' }
$root = (New-Item -ItemType Directory -Force .lake/pilot).FullName
$out = (New-Item -ItemType Directory -Force "$root/PRAProver/Metatheory/PRA").FullName
Push-Location $Source
try {
  lean -o "$out/Defs.olean" $file
  if ($LASTEXITCODE -ne 0) { throw 'PRA definitions failed' }
} finally { Pop-Location }
$old = $env:LEAN_PATH
try {
  $env:LEAN_PATH = $root + [IO.Path]::PathSeparator + (Resolve-Path .lake/build/lib/lean).Path
  lean pilot/PRAProver.lean
  if ($LASTEXITCODE -ne 0) { throw 'Translation failed' }
} finally { $env:LEAN_PATH = $old }
