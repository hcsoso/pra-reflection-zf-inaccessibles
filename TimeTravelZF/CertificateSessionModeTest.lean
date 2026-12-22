import TimeTravelZF.CertificateSessionRestartData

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

theorem numeralNarrow (d : Nat) : ArithmeticRow.narrow (.numeral (n := 2) d) := by
  induction d with
  | zero => exact ArithmeticRow.narrowOfWidth _ (by decide)
  | succ d ih =>
    change ArithmeticRow.narrow (.unary .succ (.numeral (n := 2) d))
    rw [Term.unary,ArithmeticRow.narrow]
    refine ⟨by decide,?_⟩
    intro i
    exact Fin.cases ih (fun j => Fin.elim0 j) i

theorem modeShallow (d : Nat) : Gates.shallow (modeAt d (.var (n := 2) 1)) := by
  have e : Gates.shallow (modeAt 0 (.var (n := 2) 1)) :=
    Gates.shallowOfWidth _ (by decide)
  unfold modeAt at e ⊢
  rw [Gates.shallow,Gates.shallow,Gates.shallow] at e ⊢
  exact ⟨e.1,e.2.1,numeralNarrow d⟩

def modeTest (d : Nat) : Program 2 := Inputs.Test.code (modeAt d (.var 1))

def testMode (gt : 3 < slot.arity) (d : Nat) (a t : Term n) :
    Procedure slot Δ (Gates.relates (modeAt d t) (.binary (modeTest d) a t)) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  have r := Gates.shallowTest (Δ := Δ) gt σ _ (modeShallow d)
  rw [modeSubst] at r
  exact r

def casesOnMode (gt : 3 < slot.arity) (d : Nat) (yes no : Program 2)
    (hit : Procedure slot (modeAt d t :: Δ) (advances D a table t (.binary yes a t)))
    (miss : Procedure slot ((modeAt d t).neg :: Δ) (advances D a table t (.binary no a t))) :
    Procedure slot Δ (advances D a table t (.binary (.ifOne (modeTest d) yes no) a t)) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  have choice (Γ : List (Formula n)) :=
    Gates.choose (slot := slot) gt (Gates.selection
      (ArithmeticRow.refl (Δ := Γ) (.app (modeTest d) σ)) (.refl (.app yes σ)) (.refl (.app no σ)))
  let A := modeAt d t
  refine Service.byCases (A := A) gt (.impIntro ?_) (.impIntro ?_)
  · have chk := testMode (Δ := A :: Δ) gt d a t
    have e := chk.conjLeft.impElim (.logical (.premise .zero))
    exact transport gt ((choice _).conjLeft.impElim e) hit
  · have chk := testMode (Δ := A.neg :: Δ) gt d a t
    have e : Procedure slot (A.neg :: Δ) (Formula.eq (.binary (modeTest d) a t) .one).neg := by
      refine .impElim (.impIntro (.impIntro ?_)) chk.conjRight
      exact .impElim (.logical (.premise (.succ (.succ .zero))))
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
    exact transport gt ((choice _).conjRight.impElim e) miss

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded