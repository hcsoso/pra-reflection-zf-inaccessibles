import TimeTravelZF.CertificateDestinationPatched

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





def promoted (r : History.Row m) : History.Row (m+1) :=
  ⟨rise r.log,rise r.board,rise r.key,rise r.marker,rise r.amount,rise r.first,
   rise r.second,rise r.domain,rise r.graph,rise r.grade,rise r.tape⟩

theorem promotedPayload (p labels extra : Term m) (src : History.Row m) :
    rise (Restart.payload p src labels extra) =
      Restart.payload (rise p) (promoted src) (rise labels) (rise extra) := by
  simp only [Restart.payload,History.Generate.encode,promoted,TreeScan.Travel.pair,
    rise,Term.rename_binary]

def trialMapEdge {τ₁ : Slots 2 (m+1)}
    (D : Session) (room : LoadRoom D.k slot)
    (width : Slot.formulaPeak (Transit.issueLaw D.k) < slot.arity)
    (paid : S.Paid slot) (v : Admissible localInputs τ₁ (layer B))
    (p labels base aux y z : Term m) (src : History.Row m)
    (start : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise src.tape)) (q 0)))
    (ready : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ₁ (Restart.available D.k (History.header (startInput D.fuel D.k (rise p)))
        (promoted src) (rise labels))))
    (num : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ₁ (D.numerical (rise (Restart.payload p src labels (TreeScan.Travel.pair base aux)))
        (rise y) (rise z) (.var 0)))) :
    let slots := patch paid (slot.plug τ₁ (Slot.trialMap D p labels base aux y z src))
    HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      ((Family.plain (Δ := localInputs) (Family.transition D.k)).atArgs
        (front (postArgs D.k slots 28) q)) := by
  unfold Slot.trialMap
  simp only [promotedPayload] at num ⊢
  exact patchedTrial D room width paid v (rise p) (rise labels)
    (rise (TreeScan.Travel.pair base aux)) (rise y) (rise z) (.var 0)
    (promoted src) start ready num

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode