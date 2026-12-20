import TimeTravelZF.CertificatePolicyStartPair

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy, run → queueRun
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block renaming queued → queueAt
open Frozen (launchQueue selector commandAt contents)
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
variable {run back : Program 3}

def payload (p r l b a : Term n) :=
  Travel.pair p (Travel.pair r (Travel.pair l (Travel.pair b a)))

def selection (k : Nat) (c p r l b a : Term n) :=
  Formula.eq (.unary selector (Launch.root k c (payload p r l b a))) (.unary selectCode a)

def selectProof (k : Nat) (c p r l b a : Term n) :
    Proof [] (selection k c p r l b a) := by
  let h := Launch.root k c (payload p r l b a)
  let f : Fin 1 → Term n := Fin.cases h Fin.elim0
  have e := Inputs.Test.termEq (Δ := []) f (commandAt (.var 0))
  simp only [commandAt,Restart.parcel,snd,Term.subst_unary,Term.subst] at e
  have root := (Launch.readRoot (Δ := []) k c (payload p r l b a)).data
  exact unaryComp selectCode (Inputs.Test.term (commandAt (.var 0))) f
    (e.eqTrans (Generate.rightField (Generate.rightField (Generate.rightField (Generate.rightField root)))))

def selectSchema (k : Nat) : Formula 6 :=
  selection k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def selectInput (lt : Slot.formulaPeak (selectSchema k) < slot.arity) (c p r l b a : Term n) :
    Procedure slot Δ (selection k c p r l b a) := by
  let f : Fin 6 → Term n := Fin.cases c (Fin.cases p (Fin.cases r (triple l b a)))
  have d : Procedure slot Δ ((selectSchema k).subst f) :=
    .fixed f (selectProof k _ _ _ _ _ _) lt
  simp only [selectSchema,selection,Formula.subst,Term.subst_unary,rootSub,payload,Travel.pair,
    Term.subst_binary,Term.subst] at d
  exact d

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
