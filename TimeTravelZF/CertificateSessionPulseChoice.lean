import TimeTravelZF.CertificateSessionTerminalTrial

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

namespace TagChoice

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → chooseCommand, tagged → taggedWord, testTag → compareTag
open TreeScan.Travel.Agreement ProofTree
variable {i v x y : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt roofTicket roofEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router untouched)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)

def sendSeven (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 7 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary roofTicket i w g)) := by
  refine .chainEq gt (applySwitch (j := 7) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 14) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 7) (a := 8) gt (by decide) _ _ i v g x

def replySeven (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 7 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary Unary.resumeCode i w g)) := by
  refine .chainEq gt (applySwitch (j := 7) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 7) (a := 15) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 7) (a := 8) gt (by decide) _ _ i v g x

def pairOrder (v : Term n) :=
  Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero)

def pulseLaw (i v g x : Term n) :=
  let w := Travel.pair v (taggedWord 7 x)
  Formula.conj (.eq (.ternary router g v (taggedWord 7 x)) (taggedWord 7 x))
    (.conj (.eq (.ternary roofTicket i w g) (pairOrder v))
      (.eq (.ternary Unary.resumeCode i w g) (.ternary router g v (.unary selectCode x))))

def pulseSchema : Formula 4 := pulseLaw (.var 0) (.var 1) (.var 2) (.var 3)

def pulseProof : Proof [] pulseSchema :=
  .conjIntro (untouched (j := 7) (by decide) _ _ _)
    (.conjIntro (roofEq _ _ _ _) (Unary.resumeEq _ _ _ _))

def pulseAt (lt : Slot.formulaPeak pulseSchema < slot.arity) (i v g x : Term n) :
    Procedure slot Δ (pulseLaw i v g x) := by
  let σ : Fin 4 → Term n := Fin.cases i (triple v g x)
  have r : Procedure slot Δ (pulseSchema.subst σ) := .fixed σ pulseProof lt
  have e : pulseSchema.subst σ = pulseLaw i v g x := by
    simp only [pulseSchema,pulseLaw,Formula.subst,Term.subst_ternary,
      Term.subst_unary,Term.subst]
    (subst_formulas pairOrder taggedWord Travel.pair)
    all_goals simp only [Generate.decode,fst,snd,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [e] at r
  exact r

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
