import TimeTravelZF.CertificateSessionPullLog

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

open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {k : Nat} {g : Term n}

open Arithmetic.Certificate.Uniform.Fields (lookupStored)
open Inaccessible.Induction.Stored

def useReturns (q : Program 1) (base g z : Term n)
    (ok : Procedure slot Δ (returnsTo q base g))
    (hit : Procedure slot Δ (Travel.mem g z))
    (miss : Procedure slot Δ (prior q z).neg) :
    Procedure slot Δ (Travel.mem base z) := by
  unfold returnsTo at ok
  have r := Procedure.allElim z ok
  simp only [Formula.instantiate,Travel.mem,prior,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] at r
  exact (r.impElim hit).impElim miss

theorem liftReturns (q : Program 1) (base g : Term n) :
    (returnsTo q base g).weaken = returnsTo q (rise base) (rise g) := by
  have eq (x : Term n) :
      (rise x).rename (Fin.cases 0 (fun i => i.succ.succ) : Fin (n+1) → Fin (n+2)) =
      rise (rise x) := by
    unfold rise
    induction x with
    | var => rfl
    | app f xs ih => exact congrArg (Term.app f) (funext ih)
  simp only [returnsTo,Travel.mem,prior,Formula.neg,Formula.weaken,Formula.rename,Term.rename_binary,
    Term.rename_one,Term.rename_zero,Term.rename,Fin.cases_zero,eq]

def restoreBalance (q : Program 1) (base g : Term n) :
    Procedure slot Δ (.imp (returnsTo q base g) (.imp (solvent q base) (solvent q g))) := by
  refine .impIntro (.impIntro (.allIntro (.impIntro ?_)))
  rw [atBalance]
  let B := Travel.mem (rise g) (.var 0)
  let C := (prior q (.var (n := n+1) 0)).neg
  let Γ := C :: B :: (solvent q base :: returnsTo q base g :: Δ).map Formula.weaken
  refine .impIntro ?_
  have law : Procedure slot Γ (returnsTo q base g).weaken :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  rw [liftReturns] at law
  have src : Procedure slot Γ (solvent q base).weaken :=
    .logical (.premise (.succ (.succ .zero)))
  unfold solvent at src
  rw [wkValid] at src
  have hit := useReturns q (rise base) (rise g) (.var 0) law (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))
  have row := lookupStored src hit
  rw [atBalance] at row
  exact row.impElim (.logical (.premise .zero))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded