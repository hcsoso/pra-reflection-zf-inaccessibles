import TimeTravelZF.CertificateDestinationIssued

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
variable {slot : Slot 2} {Γ : List (Formula 2)} {w₀ g₀ : Term 2}
variable {q : Fin 4 → Term 2}

def properTest : Formula 2 := .eq (.binary Inaccessible.proper (.var 0) (.var 1)) .one

def fromMarkedEdge (low : Slot.formulaPeak properTest < slot.arity)
    {a b : Term m} {dest : Term 2}
    (start : Proof Γ (.eq (slot.expr (τ 0) a) (q 0)))
    (finish : Proof Γ (.eq (slot.expr (τ 0) b) dest))
    (h : HistoryRow L Γ w₀ g₀ (slot.form τ (.eq (.binary Inaccessible.proper a b) .one))) :
    HistoryRow L Γ w₀ g₀ ((Family.plain (Δ := Γ) (Family.transition k)).atArgs (front dest q)) := by
  let xs := front (slot.expr (τ 0) a) (front (slot.expr (τ 0) b) Fin.elim0)
  let e := slot.staticForm (Δ := Γ) (canonical xs) properTest low
  let r := HistoryRow.cast (a := slot.form (canonical xs) properTest) h e.symmEq
  exact r.cast (relMove Inaccessible.proper start finish)

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode