import TimeTravelZF.CertificateSessionMinimumGate
import TimeTravelZF.CertificateSessionHistoryMinimum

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances OrdinaryArm)

def moveObserved (gt : 3 < slot.arity) {q r i : Term n}
    (h : Procedure slot Δ (D.minimumObserved a i q))
    (e : Procedure slot Δ (.eq q r)) :
    Procedure slot Δ (D.minimumObserved a i r) := by
  let pair (v : Term n) := Procedure.binary gt .pairCode (.small gt (.refl v)) e
  let v := reg D.k D.policy (packed D.fuel D.k a)
  exact join gt
    (.chainEq gt h.conjLeft (.mapThree gt (Redirect.tickets D.k)
      (.small gt (.refl _)) (pair (v i)) (.small gt (.refl _))))
    (.chainEq gt h.conjRight (.mapThree gt (Redirect.updates D.k)
      (.small gt (.refl _)) (pair (v (.unary .succ i))) (.small gt (.refl _))))

/-- The part of a minimum restart that depends on one body. -/
def RestartAt (slot : Slot 2) (D : Session) (a table t : Term n) (e : Entry) :=
  ∀ {Γ : List (Formula n)}, Procedure slot Γ (D.waitingState a table t) →
    Procedure slot Γ (modeAt 2 t) → Procedure slot Γ (matchesAt e t) →
    Procedure slot Γ (D.minimumObserved a (.unary .succ (clock t)) (D.minimumWord e.resume a t)) →
    Procedure slot Γ (advances D a table t (.binary e.next a t))

def restartList (gt : 3 < slot.arity) (a table t u q : Term n) (L : List Entry)
    (body : ∀ e ∈ L, RestartAt slot D a table t e) {Γ : List (Formula n)}
    (wait : Procedure slot Γ (D.waitingState a table t))
    (tag : Procedure slot Γ (modeAt 2 t))
    (obs : Procedure slot Γ (D.minimumObserved a (.unary .succ (clock t)) q))
    (ok : Procedure slot Γ (choices D a t u q L)) :
    Procedure slot Γ (advances D a table t u) := by
  match L with
  | [] => exact .impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) ok
  | e :: L =>
    let A := jointHit D a t u q e
    let Ξ := choices D a t u q (e :: L) :: D.minimumObserved a (.unary .succ (clock t)) q ::
      modeAt 2 t :: D.waitingState a table t :: Γ
    refine .impElim (.impElim (.impElim (.impElim
      (.impIntro (.impIntro (.impIntro (.impIntro ?_)))) wait) tag) obs) ok
    refine Service.byCases (A := A) gt (.impIntro ?_) (.impIntro ?_)
    · have h : Procedure slot (A :: Ξ) A := .logical (.premise .zero)
      have seen := moveObserved (D := D) (a := a) (i := .unary .succ (clock t)) gt
        (.logical (.premise (.succ (.succ .zero)))) h.conjRight.conjRight
      exact CommandProof.transport (D := D) (a := a) (table := table) (t := t) gt h.conjRight.conjLeft
        (body e (by simp) (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
          (.logical (.premise (.succ (.succ (.succ .zero))))) h.conjLeft seen)
    · exact restartList gt a table t u q L (fun e' he => body e' (List.mem_cons_of_mem _ he))
        (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
        (.logical (.premise (.succ (.succ (.succ .zero)))))
        (.logical (.premise (.succ (.succ .zero))))
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

def arm (room : BranchRoom D.k slot)
    (bound : Slot.formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (L : List Entry) (testEq : D.test = Mode.Screen.ordinary D.k (rawGate D.k L))
    {f h : Nat → Program 3} {rest back : Program 3}
    (send : D.send = offerTable f rest) (reply : D.reply = offerTable h back)
    (issue : f 2 = emitSelected D.k (request L)) (answer : h 2 = updateSelected D.k (request L))
    (body : ∀ e ∈ L, RestartAt slot D a table t e) :
    OrdinaryArm slot D 2 (register L) a table t := by
  intro Γ old yes skip tag
  have miss := fallbackProof (Δ := Γ) (D := D) room.wide room.fields t L testEq
  have ok := fromFallback (D := D) (a := a) (table := table) (t := t)
    room.wide bound L miss old yes skip tag
  have pair := dispatchOffer (D := D) (a := a) (table := table) (d := 2) (t := t)
    room send reply (by decide) tag old yes
  rw [issue,answer] at pair
  have both := selectObserved (D := D) (a := a) (t := t) room.toLoadRoom L ok pair.conjRight
  exact restartList (D := D) room.wide a table t _ (D.minimumWord (request L) a t) L body
    pair.conjLeft tag both.conjLeft both.conjRight

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
