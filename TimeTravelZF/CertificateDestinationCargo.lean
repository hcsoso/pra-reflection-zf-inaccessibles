import TimeTravelZF.CertificateDestinationInputs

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

open Template.Bundle (front frontOk)
open Admission.Verify.Issue.Journal.Return (Spec)
variable {l₀ t₀ p₀ s₀ input log frame : Term 2}

def cargo (k : Nat) (σ : Slots 2 26) (l t s p : Term 2) : Fin 7 → Term 2 :=
  let u := arrived k σ l t p
  front (u 27) (front (u 0) (front (u 1)
    (front l (front t (front s (front p Fin.elim0))))))

def Resources.cargoOk (res : Resources S k σ)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hs : Proof localInputs (expression (layer B) s₀))
    (hp : Proof localInputs (expression (layer B) p₀)) :
    ∀ j, Proof localInputs (expression (layer B) (cargo k σ l₀ t₀ s₀ p₀ j)) :=
  let v := res.arrivedOk hl ht hp
  frontOk (v 27) (frontOk (v 0) (frontOk (v 1) (frontOk hl
    (frontOk ht (frontOk hs (frontOk hp (fun j => Fin.elim0 j)))))))

def cargoAgreement (k : Nat) (σ : Slots 2 26) (l t s p log frame : Term 2) :
    Spec.Boundary localInputs (Spec.fixedArgs (bank k σ log frame) (cargo k σ l t s p))
      (arrived k σ l t p) :=
  ⟨.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _⟩

def Resources.cargoAccount (res : Resources S k σ)
    (bound : Admission.Verify.Ceiling.HeaderBound localInputs k (layer B) (σ 0 0) input)
    (hl : Proof localInputs (expression (layer B) log))
    (hf : Proof localInputs (expression (layer B) frame)) :
    Account localInputs k (layer B) input (bank k σ log frame)
      (cargo k σ l₀ t₀ s₀ p₀ 1) (cargo k σ l₀ t₀ s₀ p₀ 2) :=
  res.account bound hl hf

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode