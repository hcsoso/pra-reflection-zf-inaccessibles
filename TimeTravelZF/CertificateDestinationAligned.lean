import TimeTravelZF.CertificateDestinationTape

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 450000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)




open Walk (var raisedNext raisedZero)


open Compiler.Layout (localInputs)
open Inaccessible.Induction


open Inaccessible.Induction.Provenance.Frozen

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}


namespace Trip
variable {k : Nat} (p : S.Paid s) {σ : Slots 2 26}




open Pattern (extend replace)




open Provenance (afterPair afterSite advanced)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Admission.Verify.Issue (covers available)
open SourceProgram (value)
variable {m : Nat} {τ : Slots 2 m} {A : Formula m}

namespace Issued



open Provenance.Restart.Cutoff.Guarded.Dynamic (subL subR)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Alignment.specializePlain)
open ClaimCode.Path.ArithmeticRead renaming direct → canonical

open Template.Bundle (Family front)
open Provenance.Restart.Cutoff.Guarded
open Provenance.Restart.Cutoff.Guarded.Dynamic
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Provenance
variable {slot : Slot 2} {q : Fin 4 → Term 2}



def twoSlots (a b : Term m) : Fin 2 → Term m := Fin.cases a (Fin.cases b Fin.elim0)

theorem twoTape (k : Nat) (a b : Term m) :
    (arrivalTape k (.var 0) (.var 1)).subst (twoSlots a b) = arrivalTape k a b := by
  rw [arrivalSub]
  rfl

def alignedTape (D : Session) (p a t : Term m)
    (low : Slot.termPeak (advancedRow D.k).tape < slot.arity)
    (old : Proof localInputs (.eq (slot.expr (τ 0) (D.row a t).tape) (σ 0 16)))
    (tree : Proof localInputs (.eq (slot.expr (τ 0)
      (Frozen.pairState (D.row a t) t).receiverTree) (σ 0 22))) :
    Proof localInputs (.eq (slot.expr (τ 0)
      (nextRow D.k (History.header (startInput D.fuel D.k p)) (D.row a t)
        (Frozen.pairState (D.row a t) t).receiverTree).tape) (postArgs D.k σ 28)) := by
  let x := (D.row a t).tape
  let y := (Frozen.pairState (D.row a t) t).receiverTree
  have aligned : ∀ i, Proof localInputs (.eq (slot.plug τ (twoSlots x y) 0 i)
      (slot.plug σ (twoSlots (.var 16) (.var 22)) 0 i)) :=
    Fin.cases old (Fin.cases tree (fun j => Fin.elim0 j))
  let h := Template.Alignment.markedExpr slot aligned (arrivalTape D.k (.var 0) (.var 1))
  rw [slot.plugTerm,slot.plugTerm,twoTape,twoTape] at h
  rw [arrivalEq]
  exact h.eqTrans (slot.staticTerm (σ 0) _ low).symmEq

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode