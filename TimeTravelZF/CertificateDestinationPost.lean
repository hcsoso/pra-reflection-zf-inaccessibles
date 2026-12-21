import TimeTravelZF.CertificateDestinationAdvance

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


def post (k : Nat) (i : Fin 29) : Term 26 :=
  let d := advancedRow k
  match i.val with
  | 0 => d.log | 1 => d.board | 2 => d.key | 3 => d.marker | 4 => d.amount
  | 5 => d.first | 6 => d.second | 7 => d.domain | 8 => d.graph | 9 => d.grade
  | 21 => .var 0 | 22 => .var 1 | 23 => .var 2 | 24 => .var 3
  | 25 => .var 4 | 26 => .var 5 | 27 => .var 17 | 28 => d.tape
  | _ => .zero

theorem postReady (k : Nat) :
    (FamilyCode.ready k).subst (post k) =
      Inaccessible.Deduction.Permanent.Merge.Reserve.History.ready k Transit.header (advancedRow k) := by
  unfold FamilyCode.ready FamilyCode.fixed Layout.scheme
  simp only [subL,Provenance.Full.subScheme,Term.subst]
  rfl

theorem postGrade (k : Nat) :
    (FamilyCode.grade k).subst (post k) = .eq (advancedRow k).grade .one := by
  unfold FamilyCode.grade FamilyCode.fixed Layout.scheme
  simp only [subL,subR,Provenance.Full.subScheme,Term.subst]
  rfl

def postArgs (k : Nat) (σ : Slots 2 26) (i : Fin 29) := Pattern.expr (σ 0) (post k i)

def Resources.postFacts (res : Resources S k σ) :
    S.fact (Pattern.form (ClaimCode.Path.ArithmeticRead.direct (postArgs k σ)) (FamilyCode.ready k)) ×
    S.fact (Pattern.form (ClaimCode.Path.ArithmeticRead.direct (postArgs k σ)) (FamilyCode.grade k)) := by
  have a := Template.Alignment.specializePlain res.valid (post k) (FamilyCode.ready k)
  have b := Template.Alignment.specializePlain res.valid (post k) (FamilyCode.grade k)
  rw [postReady] at a
  rw [postGrade] at b
  let h := res.progress
  exact ⟨Row.cast h.1 a,Row.cast h.2.1 b⟩

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode