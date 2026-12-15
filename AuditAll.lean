import Lean.Elab.Command
import Lean.Util.CollectAxioms
import TimeTravelZF

/-! Audit all constants loaded from the project and the pinned graph module.
Classify by module, so this includes private and generated declarations. -/

open Lean

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut mods : NameSet := {}
  let mut used : NameSet := {}
  let mut failures : Nat := 0
  for (n, info) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless (`TimeTravelZF).isPrefixOf mod || mod == `Dots.Graph do continue
    mods := mods.insert mod
    count := count + 1
    if info.isTheorem then thms := thms + 1
    let deps ← collectAxioms n
    for ax in deps do
      used := used.insert ax
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        failures := failures + 1
        if failures ≤ 8 then logError m!"{mod} / {n} uses {ax}"
  logInfo m!"Checked {count} constants including {thms} theorems in {mods.toList.length} modules."
  logInfo m!"Dependencies {used.toList}, unexpected uses {failures}."
  if thms == 0 || failures != 0 then throwError "Axiom audit failed."
