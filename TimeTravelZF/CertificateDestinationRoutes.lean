import TimeTravelZF.CertificateDestinationTransitHeader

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



open Admission.Verify.Issue.Journal.Return (Spec)

def screenPremises {τ₀ : Slots 2 29} (paid : S.Paid slot)
    (D : Spec localInputs k)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (hdr : headerOk localInputs k q (τ₀ 0))
    (start : Proof localInputs (.eq (τ₀ 0 28) (q 0)))
    (no : HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.denial.atArgs q)) :
    let slots := patch paid (slot.plug τ₀ Transit.screenMap)
    let u := arrived k slots l₀ t₀ (q 1)
    Resources S k slots →
    S.fact (Pattern.form (canonical u) (FamilyCode.physical k)) →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.premiseAt q u) := by
  intro slots u res phys
  exact res.directPremises D hl ht (vq 1) vq (screenHeader paid hdr) phys start no

def trialPremises {τ₁ : Slots 2 (m+1)}
    (D : Session) (plan : Spec localInputs D.k) (room : LoadRoom D.k slot)
    (width : Slot.formulaPeak (Transit.issueLaw D.k) < slot.arity)
    (headroom : headerWidth D.k ≤ slot.arity)
    (paid : S.Paid slot) (v : Admissible localInputs τ₁ (layer B))
    (p labels base aux y z : Term m) (src : History.Row m)
    (start : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise src.tape)) (q 0)))
    (input : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise p)) (q 1)))
    (price : Proof localInputs (.eq (slot.expr (τ₁ 0) (.unary D.fuel (rise p))) (q 2)))
    (tab : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise y)) (q 3)))
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (ready : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ₁ (Restart.available D.k (History.header (startInput D.fuel D.k (rise p)))
        (promoted src) (rise labels))))
    (num : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ₁ (D.numerical (rise (Restart.payload p src labels (TreeScan.Travel.pair base aux)))
        (rise y) (rise z) (.var 0))))
    (no : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (plan.denial.atArgs q)) :
    let slots := patch paid (slot.plug τ₁ (Slot.trialMap D p labels base aux y z src))
    let u := arrived D.k slots l₀ t₀ (q 1)
    Resources S D.k slots →
    S.fact (Pattern.form (canonical u) (FamilyCode.physical D.k)) →
    HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (plan.premiseAt q u) := by
  intro slots u res phys
  let x := rise (Restart.payload p src labels (TreeScan.Travel.pair base aux))
  let hdr := transitHeader (l₀ := l₀) (t₀ := t₀) D paid headroom (rise p) x (rise y)
    (D.loop x (rise z) (.var 0)) input price tab
  let proper := trialMapEdge D room width paid v p labels base aux y z src start ready num
  exact res.premises plan hl ht (vq 1) vq hdr phys proper no

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode