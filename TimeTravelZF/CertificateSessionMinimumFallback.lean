import TimeTravelZF.CertificateSessionMinimumJoint
import TimeTravelZF.CertificateSessionMinimumRouteLaw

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

def fallbackAt (D : Session) (t : Term n) (L : List Entry) :=
  let z := Frozen.callAddress t
  Formula.imp (available t L).neg (.eq (.unary D.test z) (.unary (legacyGate Mode.baseline D.k) z))

/-- Only the miss case of the catalogue must agree with the empty gate. -/
def fromFallback (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (L : List Entry) (fallback : Procedure slot Δ (fallbackAt D t L))
    (old : Procedure slot Δ (D.active a table t))
    (yes : Procedure slot Δ (Service.dispatch D.test t))
    (skip : Procedure slot Δ (skipped t)) (tag : Procedure slot Δ (modeAt 2 t)) :
    Procedure slot Δ (available t L) := by
  let g := packed D.fuel D.k a
  let dst := now D.k D.policy g (clock t)
  let σ : Fin 5 → Term n := Fin.cases (History.header g).budget (Fin.cases table
    (Fin.cases dst.log (Fin.cases dst.board (Fin.cases t Fin.elim0))))
  have cargo := old.conjLeft.conjLeft
  have rows := cargo.conjRight.conjLeft
  have denial := old.conjRight.conjRight.conjRight.conjLeft
  have pages := cargo.conjLeft.conjLeft.conjRight.conjRight.conjRight.conjRight
  let C := Formula.imp (Frozen.serve Mode.baseline D.k t) (.imp (skipped t) (modeAt 2 t).neg)
  have empty : Procedure slot Δ C :=
    (((MinimumRoute.applyAt Mode.baseline bound σ).impElim rows).impElim denial).impElim pages
  refine .impElim (.impElim (.impElim (.impElim (.impElim
    (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))) empty) yes) skip) tag) fallback
  let H := fallbackAt D t L :: modeAt 2 t :: skipped t :: Service.dispatch D.test t :: C :: Δ
  refine Service.byCases (A := available t L) gt (.impIntro (.logical (.premise .zero))) (.impIntro ?_)
  let Γ := (available t L).neg :: H
  have h : Procedure slot Γ (fallbackAt D t L) := .logical (.premise (.succ .zero))
  have eq := sameTest gt (h.impElim (.logical (.premise .zero)))
  have y : Procedure slot Γ (Service.dispatch D.test t) :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have fixed : Procedure slot Γ (Frozen.serve Mode.baseline D.k t) :=
    join gt y.conjLeft (.chainEq gt (.symm gt eq) y.conjRight)
  have kill : Procedure slot Γ C := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have bad := ((kill.impElim fixed).impElim (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim
    (.logical (.premise (.succ (.succ .zero))))
  exact .impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) bad

def selectObserved (room : LoadRoom D.k slot) (L : List Entry)
    (ok : Procedure slot Δ (available t L))
    (out : Procedure slot Δ (D.offerOutputs (emitSelected D.k (request L))
      (updateSelected D.k (request L)) a t)) :
    let q := D.minimumWord (request L) a t
    Procedure slot Δ (.conj (D.minimumObserved a (.unary .succ (clock t)) q)
      (choices D a t (.binary (register L) a t) q L)) := by
  let q := D.minimumWord (request L) a t
  have e : Procedure slot Δ (.eq q q) := .small room.wide (.refl _)
  exact join room.wide (minimumOutputs (D := D) (a := a) (t := t) room (request L) out e)
    (choose (D := D) room a t _ q L ok (.small room.wide (.refl _)) e)

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
