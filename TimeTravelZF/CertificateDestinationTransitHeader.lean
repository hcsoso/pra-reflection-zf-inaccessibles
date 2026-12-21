import TimeTravelZF.CertificateDestinationHeader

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





open Template.Bundle.Destination (headerOk exterior)
open Uniform.Fields (headPattern patternHead exprSub headerWidth)
variable {l₀ t₀ : Term 2}


def transitHeader (D : Session) (paid : S.Paid slot)
    (width : headerWidth D.k ≤ slot.arity)
    (p a table t : Term m)
    (input : Proof localInputs (.eq (slot.expr (τ 0) p) (q 1)))
    (price : Proof localInputs (.eq (slot.expr (τ 0) (.unary D.fuel p)) (q 2)))
    (tab : Proof localInputs (.eq (slot.expr (τ 0) table) (q 3))) :
    headerOk localInputs D.k q
      (arrived D.k (patch paid (slot.plug τ (D.transitMap p a table t))) l₀ t₀ (q 1)) := by
  refine headerFromSix tab ?_
  intro i hi
  let f := twoSlots p (.unary D.fuel p)
  have e : postArgs D.k (patch paid (slot.plug τ (D.transitMap p a table t))) i =
      slot.expr (τ 0) ((headPattern D.k i).subst f) := by
    rw [Uniform.Fields.headSub]
    have cases₀ : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
    rcases cases₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e,← slot.plugTerm]
  have aligned : ∀ j, Proof localInputs (.eq (slot.plug τ f 0 j) (twoSlots (q 1) (q 2) j)) :=
    Fin.cases input (Fin.cases price (fun j => Fin.elim0 j))
  have low : Slot.termPeak (headPattern D.k i) < slot.arity :=
    Nat.le_trans (Nat.succ_le_succ (Slot.below (fun j => Slot.termPeak (headPattern D.k j)) i))
      (Nat.le_trans (Nat.le_max_left _ _) width)
  exact (Template.Alignment.markedExpr slot aligned _).eqTrans (slot.staticTerm _ _ low).symmEq

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode