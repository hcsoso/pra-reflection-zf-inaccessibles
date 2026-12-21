import TimeTravelZF.CertificateDestinationCargo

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
open Template.Bundle.Destination (headerOk)
open Admission.Verify.Issue.Journal.Return (Spec Blueprint)
open Parameter.Slot (Ports)
variable {q : Fin 4 → Term 2} {l₀ t₀ p₀ s₀ input log frame : Term 2}
variable {owner orig x₀ c₀ y₀ i₀ a₀ d₀ : Term 2}

/-- Use a path from the original history to the destination. On the trial
route this path also includes the departure from the original history. -/
def Resources.closeIssued (res : Resources S k σ)
    (z₀ : Uniform.Fields) (P : Ports) (rest fallback : Program 3) (cmd : Program 2)
    (budgetOk : Admission.Verify.Ceiling.HeaderBound localInputs k (layer B) (σ 0 0) input)
    (hg : Proof localInputs (expression (layer B) log))
    (hf : Proof localInputs (expression (layer B) frame))
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hs : Proof localInputs (expression (layer B) s₀))
    (hp : Proof localInputs (expression (layer B) p₀))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (hdr : headerOk localInputs k q (arrived k σ l₀ t₀ p₀))
    (phys : S.fact (Pattern.form (canonical (arrived k σ l₀ t₀ p₀)) (FamilyCode.physical k)))
    (proper : HistoryRow L localInputs (layer B) (S.inside.tail 0)
      ((Family.plain (Δ := localInputs) (Family.transition k)).atArgs (front (postArgs k σ 28) q))) :
    let plan := Blueprint.actual k z₀ P rest fallback cmd
    let D := plan.spec (Blueprint.actualValid (Ξ := localInputs) k z₀ P rest fallback cmd)
    Slot.formulaPeak (FamilyCode.pages k) < D.slot.arity →
    D.recordAt (layer B) (S.inside.tail 0) (bank k σ log frame) (cargo k σ l₀ t₀ s₀ p₀)
      owner orig x₀ c₀ y₀ i₀ a₀ d₀ →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.denial.atArgs q) →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) bottom := by
  intro plan D bound record no
  let u := res.cargoOk hl ht hs hp
  let account := res.cargoAccount (l₀ := l₀) (t₀ := t₀) (s₀ := s₀) (p₀ := p₀) budgetOk hg hf
  let prem := res.premises D hl ht hp vq hdr phys proper no
  exact Blueprint.closeArchive k z₀ P rest fallback cmd account u
    (res.arrivedOk hl ht hp) vq (cargoAgreement k σ l₀ t₀ s₀ p₀ log frame)
    hdr bound record prem

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode