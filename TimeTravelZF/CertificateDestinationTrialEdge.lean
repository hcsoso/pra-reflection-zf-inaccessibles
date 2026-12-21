import TimeTravelZF.CertificateDestinationMarkedEdge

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

def trialEdge (D : Session) (room : LoadRoom D.k slot)
    (low : Slot.formulaPeak properTest < slot.arity)
    (ok : slot.Good localInputs) (v : Admissible localInputs τ (layer B))
    (p labels extra table t j : Term m) (src : History.Row m) (cfg : History.Header m)
    (dst : History.Row m) (c : Term m)
    (tape : dst.tape = D.destination (Restart.payload p src labels extra)
      (D.loop (Restart.payload p src labels extra) t j))
    (start : Proof localInputs (.eq (slot.expr (τ 0) src.tape) (q 0)))
    (finish : Proof localInputs (.eq (slot.expr (τ 0) (nextRow D.k cfg dst c).tape)
      (postArgs D.k σ 28)))
    (ready : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ (Restart.available D.k (History.header (startInput D.fuel D.k p)) src labels)))
    (num : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ (D.numerical (Restart.payload p src labels extra) table t j))) :
    HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      ((Family.plain (Δ := localInputs) (Family.transition D.k)).atArgs
        (front (postArgs D.k σ 28) q)) := by
  let h := Slot.departureProperRow D room ok v S.inside p labels extra table t j
    src cfg dst c tape ready num
  exact fromMarkedEdge low start finish h

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode