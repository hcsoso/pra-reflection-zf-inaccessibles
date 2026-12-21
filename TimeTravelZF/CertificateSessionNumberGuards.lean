import TimeTravelZF.CertificateScreenAnswer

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


open Inputs Inputs.Archive Inputs.Archive.Links
open TreeScan.Travel.Agreement ProofTree.Depth
open Track.Batch (noteAt refAt)
open Mode.Screen
open Frozen (late signs)
open Script.Scan
open Answers
open History (numberSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable {p base prev z : Term n} {raw adm : Program 1}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial

def numberIndex (t : Term n) := Links.number (refAt (fst (callKey t)))

def numberHit (D : Session) (N a table t : Term n)
    (gt : 3 < slot.arity) (h : Procedure slot Δ (D.selected N a table t)) :
    Procedure slot Δ (Formula.conj (Inputs.inRange (fst (papers t)) (numberIndex t))
      (Travel.slot (fst (papers t)) (numberIndex t) (Frozen.callAddress t))) := by
  have recovered := h.conjLeft.conjLeft.conjLeft
  have ptr := recovered.conjLeft.conjLeft.conjRight.conjLeft
  exact join gt recovered.conjRight.conjLeft ptr.conjRight.conjLeft

def readGuard (gt : 3 < slot.arity) (z base : Term n)
    (ok : Procedure slot Δ (.eq (.binary Frozen.filterCode z base) .one)) :
    Procedure slot Δ (Frozen.guardedBy z base) := by
  let σ : Fin 2 → Term n := Fin.cases z (Fin.cases base Fin.elim0)
  have r := Gates.read (Δ := Δ) gt σ
    (show QuantifierFree (Frozen.guardedBy (.var (n := 2) 0) (.var 1)) from
      .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ok
  simp only [σ,Frozen.guardedBy,Frozen.addressOf,late,key,hd,frameOf,fst,snd,Internal.lower,Travel.mem,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,
    Term.subst,Fin.cases_zero] at r
  exact r

def numberGuards (room : SeedRoom D.k slot) (p base a table t prev : Term n)
    (h : Procedure slot Δ (D.identified p base a table t prev)) :
    let z := Frozen.callAddress t
    Procedure slot Δ (.conj (prior D.site z) (Frozen.guardedBy z base)) := by
  let g := fst (papers t)
  let z := Frozen.callAddress t
  let i := numberIndex t
  let N := (History.header (startInput D.fuel D.k p)).budget
  have hit := numberHit D N a table t room.wide h.conjRight
  have log := h.conjLeft.conjLeft.conjRight.conjRight.conjLeft.conjRight
  have site := Entries.Variable.readSlot room (oldTest D.site) g .zero i z
    log.conjRight hit.conjLeft hit.conjRight
  have check := Entries.Variable.readSlot room Frozen.filterCode g base i z
    log.conjLeft hit.conjLeft hit.conjRight
  exact join room.wide site (readGuard room.wide z base check)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded