import TimeTravelZF.CertificateSessionCutChoice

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch (nextTag nextEq)
def sendFour (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 4 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary (Cutting.ticket k) i w g)) := by
  refine .chainEq gt (applySwitch (j := 4) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 8) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 4) (a := 5) gt (by decide) _ _ i v g x

def replyFour (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 4 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (nextTag 4) i w g)) := by
  refine .chainEq gt (applySwitch (j := 4) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 15) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 4) (a := 8) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 4) (a := 5) gt (by decide) _ _ i v g x

def sendFive (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 5 x)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k rest)) i w g)
      (.ternary roofTicket i w g)) := by
  refine .chainEq gt (applySwitch (j := 5) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 5) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 5) (a := 6) gt (by decide) _ _ i v g x

def replyFive (gt : 3 < slot.arity) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 5 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k rest)) i w g)
      (.ternary (Cutting.resumeCode k) i w g)) := by
  refine .chainEq gt (applySwitch (j := 5) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 15) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 5) (a := 5) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 5) (a := 6) gt (by decide) _ _ i v g x


def drawOrder (k : Nat) (v : Term n) :=
  Batch.Mixed.original (Command.issueDraw k (Generate.decode v).board (Permanent.roof .zero))

def cuts (k : Nat) (i v g x : Term n) :=
  let w := Travel.pair v (taggedWord 4 x)
  let u := Travel.pair v (taggedWord 5 x)
  Formula.conj (.eq (.ternary router g v (taggedWord 4 x)) (taggedWord 4 x))
    (.conj (.eq (.ternary (Cutting.ticket k) i w g) (drawOrder k v))
      (.conj (.eq (.ternary (nextTag 4) i w g) (taggedWord 5 (Travel.pair v x)))
        (.conj (.eq (.ternary roofTicket i u g) (pairOrder v))
          (.eq (.ternary (Cutting.resumeCode k) i u g) (Cutting.routed k g v x)))))

def cutSchema (k : Nat) : Formula 4 := cuts k (.var 0) (.var 1) (.var 2) (.var 3)

def cutProof (k : Nat) : Proof [] (cutSchema k) :=
  .conjIntro (untouched (j := 4) (by decide) _ _ _)
    (.conjIntro (Cutting.ticketEq _ _ _ _ _)
      (.conjIntro (nextEq 4 _ _ _ _) (.conjIntro (roofEq _ _ _ _) (Cutting.resumeEq _ _ _ _ _))))

def cutsAt {k : Nat} (lt : Slot.formulaPeak (cutSchema k) < slot.arity) (i v g x : Term n) :
    Procedure slot Δ (cuts k i v g x) := by
  let σ : Fin 4 → Term n := Fin.cases i (triple v g x)
  have r : Procedure slot Δ ((cutSchema k).subst σ) := .fixed σ (cutProof k) lt
  have e : (cutSchema k).subst σ = cuts k i v g x := by
    simp only [cutSchema,cuts,Cutting.routed,Formula.subst,Term.subst_ternary,
      Term.subst_binary,Term.subst_unary,Term.subst]
    (subst_formulas drawOrder pairOrder taggedWord Travel.pair)
    all_goals simp only [Generate.decode,fst,snd,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [e] at r
  exact r

end TagChoice
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded