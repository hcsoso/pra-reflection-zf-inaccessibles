import TimeTravelZF.CertificateSessionContextLoad

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)
open Seal.Regular (goal depsCtx question)

def regularOutput (D : Session) (a t : Term n) : Output n :=
  let g := packed D.fuel D.k a
  let N := (History.header g).budget
  let j := Term.unary .succ (.unary .succ (clock t))
  let src := Restart.now D.k D.policy g j
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  let z := Collect.Shared.keyAt t
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate D.k g (branchArgument t) (branchProofs t) (branchFormula t)
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees (snd (snd (localData t))) z) .zero
  let m := Service.Regular.Refill.payload D.k g (branchArgument t) (branchProofs t) (branchFormula t)
  let w := Seal.Regular.frame X y
  let xs := Seal.Regular.stash d m
  let cs := Service.Regular.Refill.pairTrees X y d c m
  let nextLog := Cutting.extended D.k N .zero question .zero log w xs depsCtx src
  let tree := Cutting.cert D.k N .zero question .zero log w xs depsCtx src
  let x := Cutting.value D.k N .zero .zero w xs src
  ⟨.unary .succ j, nextLog, padLabels (snd (papers t)) 2, padLabels (fst (localData t)) 2,
    w, snoc shelf cs, goal, TreeScan.push (Service.Regular.Refill.argument y m x) xs,
    TreeScan.push (Service.Regular.Refill.witness w y m x tree) cs⟩

def regularArgs : Term n := TreeScan.push goal depsCtx

def regularLoaded (gt : 3 < slot.arity) (tr : RegularTrace slot D a table t Δ)
    (book : Procedure slot Δ (D.outputBook a (D.regularOutput a t)))
    (cargo : Procedure slot Δ (D.outputCargo a table (D.regularOutput a t)))
    (items : Procedure slot Δ (D.contextItems a table regularArgs (D.regularOutput a t))) :
    Procedure slot Δ (D.regularReady a table t) := by
  let r := D.regularOutput a t
  have sync := join gt tr.labels.conjLeft tr.labels.conjRight.conjLeft
  have data := loadContextPages (D := D) (a := a) (table := table) (r := r) (args := regularArgs)
    gt tr.final.conjLeft sync book cargo items
  have both : Procedure slot Δ (.conj (Travel.mem regularArgs (Exit.neg r.target))
      (Travel.mem regularArgs r.target)) := threeMembers gt _ _ _
  have done := finishContext (D := D) (a := a) (table := table) (r := r) (args := regularArgs)
    (origin := snd (snd (snd (clauses t)))) gt data tr.final.conjRight.conjRight.conjLeft
    both tr.step.conjRight
  exact done

def regularPriorRows (vault : RegularVaultRoom D.k slot)
    (room : RegularCargoRoom D.k slot)
    (bound : Slot.formulaPeak (PairTree.law D.k Term.var) < slot.arity)
    (tr : RegularTrace slot D a table t Δ) :
    Procedure slot Δ (D.regularTrees a table t (.unary .succ (.unary .succ (.unary .succ (clock t)))) 2) := by
  have restored := regularVault (D := D) (a := a) (table := table) (t := t)
    vault tr.start tr.matchData tr.move
  exact regularPairItems (D := D) (a := a) (table := table) (t := t)
    room bound tr.start tr.move tr.final.conjRight.conjRight.conjRight restored

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
