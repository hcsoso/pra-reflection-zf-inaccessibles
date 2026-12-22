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


namespace CommandProof

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped activeSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Joint renaming remaining → lowCases
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (waitingAt)

/-- These eight branches use the existing return deductions without any
    hypothesis about a catalogue. -/
structure FixedBranches (slot : Slot 2) (D : Session) (r : Actions) (a table t : Term n) where
  roof : Arm slot D 6 r.roof a table t
  collection : Arm slot D 7 r.collection a table t
  graph : Arm slot D 8 r.graph a table t
  counter : Arm slot D 9 r.counter a table t
  regular : OrdinaryArm slot D 1 r.regular a table t
  left : OrdinaryArm slot D 3 r.left a table t
  right : OrdinaryArm slot D 4 r.right a table t
  collect : OrdinaryArm slot D 5 r.collect a table t

def FixedBranches.ofBranches {r : Actions} (h : Branches slot D r a table t) :
    FixedBranches slot D r a table t :=
  ⟨h.roof,h.collection,h.graph,h.counter,h.regular,h.left,h.right,h.collect⟩

variable {raw : Program 1} {r : Actions}

/-- Keep the extra hypothesis at the bottom of the dispatch context.
    The only branch that reads it is the successful test for mode two. -/
def dispatchWithMinimum (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (FifthMode.law D.k Term.var) < slot.arity)
    (testEq : D.test = Mode.Screen.ordinary D.k raw)
    (h : FixedBranches slot D r a table t)
    {A : Formula n}
    (minimum : ∀ {Γ : List (Formula n)}, Position Γ A →
      Procedure slot Γ (minimumClause D r.minimum a table t)) :
    Procedure slot [Service.dispatch D.test t, D.active a table t, A]
      (advances D a table t (.binary (route r) a t)) := by
  refine casesOnMode gt 6 r.roof _ ?_ ?_
  · exact h.roof (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))
  refine casesOnMode gt 7 r.collection _ ?_ ?_
  · exact h.collection (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise .zero))
  refine casesOnMode gt 8 r.graph _ ?_ ?_
  · exact h.graph (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise .zero))
  refine casesOnMode gt 9 r.counter _ ?_ ?_
  · exact h.counter (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise .zero))
  refine casesOnMode gt 1 r.regular _ ?_ ?_
  · exact h.regular (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (join gt (.logical (.premise (.succ (.succ (.succ .zero)))))
        (join gt (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))))
      (.logical (.premise .zero))
  refine casesOnMode gt 2 r.minimum _ ?_ ?_
  · have found := minimum (Γ := modeAt 2 t :: after1 D a table t ++ [A]) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    exact (((found.impElim (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))).impElim
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))).impElim
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
        (join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero)))))))).impElim (.logical (.premise .zero))
  refine casesOnMode gt 3 r.left _ ?_ ?_
  · exact h.left (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (.logical (.premise (.succ (.succ (.succ .zero))))))))
      (.logical (.premise .zero))
  refine casesOnMode gt 4 r.right _ ?_ ?_
  · exact h.right (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))))
      (.logical (.premise .zero))
  let Γ := after4 D a table t ++ [A]
  have old : Procedure slot Γ (D.active a table t) :=
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have call : Procedure slot Γ (Service.dispatch D.test t) :=
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have skip : Procedure slot Γ (skipped t) :=
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))))
  have other : Procedure slot Γ (lowCases t) :=
    join gt skip (join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero)))))
  have last := supported gt bound testEq old call other
  exact h.collect old call skip
    ((last.impElim (.logical (.premise (.succ .zero)))).impElim (.logical (.premise .zero)))

/-- The dispatch table uses every original test. The discharged antecedent
    can now be supplied by a separately compiled history deduction. -/
def conditional (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (FifthMode.law D.k Term.var) < slot.arity)
    (testEq : D.test = Mode.Screen.ordinary D.k raw) (eq : D.command = route r)
    (h : FixedBranches slot D r (.var (n := n+3) (Fin.succ (Fin.succ 0)))
      (.var (Fin.succ 0)) (.var 0)) :
    Procedure slot [] (.imp (minimumLaw D r.minimum n) (D.contract n)) := by
  refine .impIntro (.allIntro (.allIntro (.allIntro (.impIntro (.impIntro ?_)))))
  rw [eq]
  exact dispatchWithMinimum gt bound testEq h
    (fun p => reopenMinimum (.logical (.premise p)))

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
