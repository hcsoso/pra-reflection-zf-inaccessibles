import TimeTravelZF.CertificateDestinationStep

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

open Template.Bundle (Family front frontOk)
open Template.Bundle.Destination (headerOk)
open Admission.Verify.Issue.Journal.Return (Spec)
variable {q : Fin 4 → Term 2} {l₀ t₀ p₀ : Term 2}

def Resources.premises (res : Resources S k σ) (D : Spec localInputs k)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hp : Proof localInputs (expression (layer B) p₀))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (hdr : headerOk localInputs k q (arrived k σ l₀ t₀ p₀))
    (phys : S.fact (Pattern.form (canonical (arrived k σ l₀ t₀ p₀)) (FamilyCode.physical k)))
    (proper : HistoryRow L localInputs (layer B) (S.inside.tail 0)
      ((Family.plain (Δ := localInputs) (Family.transition k)).atArgs (front (postArgs k σ 28) q)))
    (no : HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.denial.atArgs q)) :
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (D.premiseAt q (arrived k σ l₀ t₀ p₀)) := by
  let ctx := S.inside.valid 0
  let v := res.arrivedOk hl ht hp
  let legal := Row.history (res.legal hdr) L
  let both := Family.join (Family.plain (Family.transition k)) (Family.plain (Family.legalNext k))
    ctx (frontOk (res.postValid 28) vq) proper legal
  exact D.premiseIntro ctx vq v (res.fixedFacts hl ht hp phys) both no

def Resources.directPremises (res : Resources S k σ) (D : Spec localInputs k)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hp : Proof localInputs (expression (layer B) p₀))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (hdr : headerOk localInputs k q (arrived k σ l₀ t₀ p₀))
    (phys : S.fact (Pattern.form (canonical (arrived k σ l₀ t₀ p₀)) (FamilyCode.physical k)))
    (start : Proof localInputs (.eq (σ 0 16) (q 0)))
    (no : HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.denial.atArgs q)) :
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (D.premiseAt q (arrived k σ l₀ t₀ p₀)) :=
  res.premises D hl ht hp vq hdr phys (Row.history (res.edge start) L) no

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode