import TimeTravelZF.BoundaryTIProvenanceFrozenPairs

namespace TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Adapt
open Lean

/-- Specialize each use at its actual service frame. Reject unrecognized
frames instead of assuming the frozen mask for arbitrary writes. -/
def frameWrites (e : Expr) : Expr :=
  e.replace fun part => Id.run do
    unless part.isAppOfArity ``TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Records.pairStep 14 do return none
    let args := part.getAppArgs
    let frame := args.back!
    let fields := frame.getAppArgs
    let commonArgs := args.pop
    if frame.isAppOfArity ``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.serviceFrame 5 then
      return some (mkAppN (mkConst ``pairFive) (commonArgs ++ fields.extract 1 5))
    if frame.isAppOfArity ``TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.triggerFrame 6 then
      let rest := commonArgs ++ fields.extract 2 6
      match fields[1]!.nat? with
      | some 3 => return some (mkAppN (mkConst ``pairThree) rest)
      | some 4 => return some (mkAppN (mkConst ``pairFour) rest)
      | _ => return none
    return none

def specializeBody (target : Name) (more : List (Name × Name)) (transform : Expr → Expr) : CoreM Unit := do
  let some (.defnInfo d) := (← getEnv).find? target | throwError "missing definition {target}"
  let mut names : NameMap Name := {}
  for (x,y) in roots ++ more do names := names.insert x y
  for dep in d.type.getUsedConstants ++ d.value.getUsedConstants do
    let (_,newNames) ← (rebuild dep).run names
    names := newNames
  let dest := target.replacePrefix `TimeTravelZF.PackedEngine `TimeTravelZF.JournalEngine
  let type := replaceRefs names d.type
  let value := transform (replaceRefs names d.value)
  addAndCompile (.defnDecl {d with name := dest, type, value, all := [dest]})

end TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Adapt
