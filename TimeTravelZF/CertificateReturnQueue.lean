import TimeTravelZF.CertificateAdmissionFields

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

open Frozen (requestInit)
namespace Return

def commandForm (k : Nat) (c p r l b a : Term n) :=
  Formula.eq (.unary requestInit (Launch.root k c (payload p r l b a))) a

def commandSchema (k : Nat) : Formula 6 :=
  commandForm k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def commandProof (k : Nat) (c p r l b a : Term n) : Proof [] (commandForm k c p r l b a) := by
  let h := Launch.root k c (payload p r l b a)
  let f : Fin 1 → Term n := Fin.cases h Fin.elim0
  have e := Inputs.Test.termEq (Δ := []) f (commandAt (.var 0))
  simp only [commandAt,Restart.parcel,snd,Term.subst_unary,Term.subst] at e
  have root := (Launch.readRoot (Δ := []) k c (payload p r l b a)).data
  exact e.eqTrans (Generate.rightField (Generate.rightField (Generate.rightField (Generate.rightField root))))

def command (lt : Slot.formulaPeak (commandSchema k) < slot.arity)
    (c p r l b a : Term n) : Procedure slot Δ (commandForm k c p r l b a) := by
  let σ : Fin 6 → Term n := (Fin.cases c (Fin.cases p (Fin.cases r (Fin.cases l (Fin.cases b (Fin.cases a Fin.elim0))))))
  have h : Procedure slot Δ ((commandSchema k).subst σ) :=
    .fixed σ (commandProof k _ _ _ _ _ _) lt
  simp only [commandSchema,commandForm,rootSub,payload,Travel.pair,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst] at h
  exact h

def firstPair (k : Nat) (run back : Program 3) (g : Term n) :
    let send := tickets k run
    let recv := updatesAt back
    ArithmeticRow Δ (.eq (queueRun k requestInit send recv g .zero)
      (Travel.pair (.unary (firstRow k) g) (.unary requestInit g))) := by
  have r : ArithmeticRow Δ (.eq (queueRun k requestInit (tickets k run) (updatesAt back) g .zero)
      (.unary (pairCode.apply₂ (firstRow k) requestInit) g)) :=
    ⟨recBase g _ _,fun _ _ => trivial⟩
  let f : Fin 1 → Term n := Fin.cases g Fin.elim0
  exact r.eqTrans (.binaryApp .pairCode (.refl (.app (firstRow k) f)) (.refl (.app requestInit f)))

def request (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (bound : Slot.formulaPeak (commandSchema k) < slot.arity)
    (M : Model) (run back : Program 3) (p : Term n) (src : Row n) (labels g aux : Term n) :
    let a := Travel.pair p (contents src labels g aux)
    let h := Packed.input M k a
    Procedure slot Δ (.eq (queueAt k requestInit run back h .zero) aux) := by
  let a := Travel.pair p (contents src labels g aux)
  let h := Packed.input M k a
  exact .chainEq gt (.second lt (.small gt (firstPair k run back h)))
    (command bound (.unary (Packed.fuel M k) a) p (Generate.encode src) labels g aux)

end Return
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
