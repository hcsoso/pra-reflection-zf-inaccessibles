import TimeTravelZF.CertificateSessionGraphStepTables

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket roofEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Thin (pop)
open TagChoice (applySwitch pairOrder)

private def graphSend (gt : 3 < slot.arity) (k : Nat) (f : Nat → Program 3)
    (tail : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 19 x)
    let p := offerTable f (selectTag 20 roofTicket tail)
    Procedure slot Δ (.eq (.ternary (tickets k (runAt k p)) i w g)
      (.ternary roofTicket i w g)) := by
  refine .chainEq gt (applySwitch (j := 19) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 5) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 6) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 3) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 9) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 10) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 19) (a := 20) gt (by decide) _ _ i v g x

private def graphReply (gt : 3 < slot.arity) (k : Nat) (f : Nat → Program 3)
    (tail : Program 3) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 19 x)
    let p := offerTable f (selectTag 20 pop tail)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt k p)) i w g)
      (.ternary pop i w g)) := by
  refine .chainEq gt (applySwitch (j := 19) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 15) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 5) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 6) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 3) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 9) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 19) (a := 10) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 19) (a := 20) gt (by decide) _ _ i v g x

def graphStepLaw (i v g x : Term n) :=
  let w := Travel.pair v (taggedWord 19 x)
  Formula.conj (.eq (.ternary roofTicket i w g) (pairOrder v))
    (.eq (.ternary pop i w g) x)

def graphStepSchema : Formula 4 := graphStepLaw (.var 0) (.var 1) (.var 2) (.var 3)

structure GraphRoom (k : Nat) (slot : Slot 2) extends CallbackRoom k slot where
  graphRead : Slot.formulaPeak graphStepSchema < slot.arity

private def graphReadAt (lt : Slot.formulaPeak graphStepSchema < slot.arity) (i v g x : Term n) :
    Procedure slot Δ (graphStepLaw i v g x) := by
  let σ : Fin 4 → Term n := Fin.cases i (triple v g x)
  have pr : Proof [] graphStepSchema :=
    .conjIntro (roofEq _ _ _ _) (Collect.LocalPair.popNext _ _ _ _)
  have r : Procedure slot Δ (graphStepSchema.subst σ) := .fixed σ pr lt
  have e : graphStepSchema.subst σ = graphStepLaw i v g x := by
    simp only [graphStepSchema,graphStepLaw,Formula.subst,Term.subst_ternary,
      Term.subst]
    (subst_formulas pairOrder taggedWord Travel.pair)
    all_goals simp only [Generate.decode,fst,snd,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [e] at r
  exact r

def graphStep (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (.unary .succ (clock t))
  let r := CommandProof.outputAt D .graph a t
  Formula.conj (.eq (instruction D.k D.policy g j) (pairOrder (reg D.k D.policy g j)))
    (.eq (D.qAt a r.time) (CommandProof.message (originAt t) r))

/-- The register advances once while the graph response is held. The reply reads
    the saved response in the queue paired with the new register. -/
def graphStepAt (room : GraphRoom D.k slot) (programs : GraphTables D)
    (record : Procedure slot Δ (D.graphRecord a table t)) :
    Procedure slot Δ (D.graphStep a t) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (.unary .succ (clock t))
  let v := reg D.k D.policy g
  let i := Travel.pair j (v j)
  let y := v (.unary .succ j)
  let x := CommandProof.message (originAt t) (CommandProof.outputAt D .graph a t)
  let w := taggedWord 19 x
  have out := OutputRun.output (k := D.k) (init := D.init) (emit := tickets D.k (runAt D.k D.send))
    (decide := updatesAt (replyAt D.k D.reply)) (i := j) (g := g) (x := w) gt room.fields
    record.conjRight.conjRight.conjRight.conjRight.conjRight
  have left : Procedure slot Δ (.eq (.ternary (tickets D.k (runAt D.k D.send)) j
      (Travel.pair (v j) w) g) (pairOrder (v j))) := by
    rw [programs.send, programs.sendTail]
    exact .chainEq gt (graphSend gt D.k _ programs.tail j (v j) g x)
      (graphReadAt room.graphRead j (v j) g x).conjLeft
  have right : Procedure slot Δ (.eq (.ternary (updatesAt (replyAt D.k D.reply)) i
      (Travel.pair y w) g) x) := by
    rw [programs.reply, programs.replyTail]
    exact .chainEq gt (graphReply gt D.k _ programs.fallback i y g x)
      (graphReadAt room.graphRead i y g x).conjRight
  exact join gt (.chainEq gt out.conjLeft left) (.chainEq gt out.conjRight right)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
