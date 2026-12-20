import TimeTravelZF.CertificateSessionTagStep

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
set_option maxHeartbeats 900000

namespace TagRun
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open TreeScan.Travel.Agreement.ProofTree.Depth
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels renaming stepCode → labelStep, next → taggedNext, labelAt → tagAt
variable {init : Program 1} {emit decide : Program 3} {x y l u : Term n}

open BankTrace


def runLaw (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  Formula.imp (atIndex k init emit decide g .zero)
    (.imp (Inputs.passes (checks k (taggedPolicy k init emit decide)) i g)
      (atIndex k init emit decide g i))

theorem runSub (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (emit decide : Program 3) (g i : Term n) :
    (runLaw k init emit decide g i).subst σ =
      runLaw k init emit decide (g.subst σ) (i.subst σ) := by
  simp only [runLaw,atIndex,Formula.subst,localSub,tagTape,reg,
    Inputs.passes,Inputs.bad,Term.subst_binary,Term.subst_zero]

def inductionTags (gt : 3 < slot.arity) (bound : Slot.formulaPeak (schema k) < slot.arity)
    (init : Program 1) (emit decide : Program 3) (g i : Term n) :
    Procedure slot Δ (runLaw k init emit decide g i) := by
  let A := runLaw k init emit decide (rise g) (.var 0)
  have free : QuantifierFree A := by repeat' constructor
  have all : Procedure slot Δ (.all A) := by
    refine .induction A free ?_ ?_
    · simp only [A,Formula.instantiate,runSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,runSub,stepRise,Term.subst,Fin.cases_zero]
      let B := atIndex k init emit decide (rise g) .zero
      let C := Inputs.passes (checks k (taggedPolicy k init emit decide))
        (.unary .succ (.var 0)) (rise g)
      have h : Procedure slot (C :: B :: A :: Δ.map Formula.weaken) C := .logical (.premise .zero)
      have both := Arithmetic.Certificate.Parameter.Gates.tests gt h
      refine .impIntro (.impIntro (.impIntro (step (init := init) (emit := emit)
        (decide := decide) (g := rise g) (idx := .var 0) gt bound (guardAt gt both.conjRight) ?_)))
      exact .impElim (.impElim (.logical (.premise (.succ (.succ .zero))))
        (.logical (.premise (.succ .zero)))) both.conjLeft
  simpa only [A,Formula.instantiate,runSub,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim i all

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
