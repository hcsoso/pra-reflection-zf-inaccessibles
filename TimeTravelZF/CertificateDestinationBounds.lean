import TimeTravelZF.CertificateDestinationAligned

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



theorem testBounds {r : Nat} {x y : Term m}
    (h : Slot.formulaPeak (.eq (.binary Inaccessible.proper x y) .one) < r) :
    Slot.formulaPeak properTest < r ∧ Slot.termPeak y < r := by
  change max (max (Slot.peak Inaccessible.proper)
    (max (Slot.termPeak x) (max (Slot.termPeak y) 0))) (Slot.termPeak (Term.one : Term m)) < r at h
  change max (max (Slot.peak Inaccessible.proper) (max 0 (max 0 0)))
    (Slot.termPeak (Term.one : Term m)) < r ∧ _
  omega

theorem issueBounds (k : Nat) (room : Slot.formulaPeak (Transit.issueLaw k) < slot.arity) :
    Slot.formulaPeak properTest < slot.arity ∧ Slot.termPeak (advancedRow k).tape < slot.arity := by
  have f : Slot.formulaPeak (Transit.funded k) < slot.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room
  have a : Slot.formulaPeak (moved k) < slot.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) f
  apply testBounds (x := Transit.row.tape)
  exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
    (Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) a))

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode