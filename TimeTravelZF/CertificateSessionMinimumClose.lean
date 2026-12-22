import TimeTravelZF.CertificateSessionMinimumBinding
import TimeTravelZF.CertificateSessionMinimumResume

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
namespace MinimumBody
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming code → permitCode

open CommandProof (minimumClause)
open Travel.Agreement.ProofTree.Depth.Ledger renaming funded → fundedProgram
open Arithmetic.Certificate
open History.Generate (triple)

def wrapped (k : Nat) (s : Suffix) :=
  Program.ifOne (fundedProgram (permitCode k)) (constNat 1 1) (fundedProgram s.gate)

def wrappedMiss (gt : 3 < slot.arity) (k : Nat) (t : Term n) (s : Suffix)
    (no : let z := Frozen.callAddress t
          Procedure slot Δ (.eq (.unary s.gate z) (.unary GateCode.fallback z))) :
    let z := Frozen.callAddress t
    Procedure slot Δ (.eq (.unary (wrapped k s) z) (.unary (legacyGate Mode.baseline k) z)) := by
  let z := Frozen.callAddress t
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let x := Term.app (fundedProgram (permitCode k)) σ
  let y := Term.app (constNat 1 1) σ
  let c := fundedProgram s.gate
  let d := fundedProgram GateCode.fallback
  have e : Procedure slot Δ (.eq (.unary c z) (.unary d z)) :=
    paidCongr gt _ _ no
  have eq (r : Program 1) := Gates.selection (Δ := Δ) (.refl x) (.refl y) (.refl (.app r σ))
  exact .chainEq gt (.small gt (eq c)) (.chainEq gt
    (.mapThree gt .ifZero (.small gt (.refl _))
      (.mapThree gt .ifZero (.small gt (.refl _)) e (.small gt (.refl _))) e)
    (.small gt (eq d).symmEq))


def wrappedScreen (gt : 3 < slot.arity) (k : Nat) (t : Term n) (s : Suffix) :
    let z := Frozen.callAddress t
    Procedure slot Δ (.imp (.eq (.unary s.gate z) (.unary GateCode.fallback z))
      (.eq (.unary (Mode.Screen.ordinary k (wrapped k s)) z) (.unary (legacyGate Mode.baseline k) z))) := by
  let z := Frozen.callAddress t
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let p := wrapped k s
  let q := legacyGate Mode.baseline k
  let A := Formula.eq (.unary catalogTest z) .one
  have eq (Γ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection (Δ := Γ)
    (.refl (.app catalogTest σ)) (.refl (.app p σ)) (.refl (.app q σ)))
  refine .impIntro (Service.byCases (A := A) gt (.impIntro ?_) (.impIntro ?_))
  · exact .chainEq gt ((eq _).conjLeft.impElim (.logical (.premise .zero)))
      (wrappedMiss gt k t s (.logical (.premise (.succ .zero))))
  · exact (eq _).conjRight.impElim (.logical (.premise .zero))

structure Routes (D : Session) (s : Suffix) where
  send : Nat → Program 3
  reply : Nat → Program 3
  rest : Program 3
  back : Program 3
  sendEq : D.send = offerTable send rest
  replyEq : D.reply = offerTable reply back
  issue : send 2 = emitSelected D.k s.resume
  answer : reply 2 = updateSelected D.k s.resume

def testAt (D : Session) (s : Suffix) (t : Term n) :=
  let z := Frozen.callAddress t
  Formula.eq (.unary D.test z) (.unary (Mode.Screen.ordinary D.k (wrapped D.k s)) z)

def conclude (room : BranchRoom D.k slot)
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (s : Suffix) (routes : Routes D s) (a table t : Term n) :
    Procedure slot Δ (.imp (claim D a table t s) (.imp (testAt D s t)
      (minimumClause D s.next a table t))) := by
  let gt := room.wide
  let A := advance D a table t s.next
  let Γ := A.neg :: modeAt 2 t :: skipped t :: Service.dispatch D.test t :: D.active a table t ::
    testAt D s t :: claim D a table t s :: Δ
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  refine Service.byCases (A := A) gt (.impIntro (.logical (.premise .zero))) (.impIntro ?_)
  have bad : Procedure slot Γ A.neg := (.logical (.premise .zero))
  have tag : Procedure slot Γ (modeAt 2 t) := (.logical (.premise (.succ .zero)))
  have skip : Procedure slot Γ (skipped t) := (.logical (.premise (.succ (.succ .zero))))
  have yes : Procedure slot Γ (Service.dispatch D.test t) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have old : Procedure slot Γ (D.active a table t) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have test : Procedure slot Γ (testAt D s t) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have rule : Procedure slot Γ (claim D a table t s) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have data := dispatchOffer (D := D) (a := a) (table := table) (t := t) (d := 2)
    room routes.sendEq routes.replyEq (by decide) tag old yes
  rw [routes.issue, routes.answer] at data
  have seen := minimumOutputs (D := D) (a := a) (t := t) room.toLoadRoom s.resume
    data.conjRight (.small gt (.refl _))
  have miss := (((rule.impElim data.conjLeft).impElim tag).impElim seen).impElim bad
  have eq := Procedure.chainEq gt test ((wrappedScreen gt D.k t s).impElim miss)
  have impossible := fromFallback (D := D) (a := a) (table := table) (t := t)
    gt bound [] (Service.constant gt eq) old yes skip tag
  exact .impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) impossible

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
