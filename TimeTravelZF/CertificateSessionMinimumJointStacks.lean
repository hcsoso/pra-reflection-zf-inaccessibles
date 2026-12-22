
import TimeTravelZF.CertificateSessionMinimumJointGuard
import TimeTravelZF.CertificateSessionSeedStack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (pairMove)
open Inaccessible.Induction
variable {Δ : List (Formula 2)} {x y : Term 2}
set_option maxHeartbeats 280000
set_option pp.maxSteps 90

namespace LaunchLog

open Slot.Launch (Symbols TestPlan)
open Slot (Ports)
variable {m : Nat}

open Template (HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open FamilyCode (inner)
variable (z : Fields) (k : Nat) (P : Ports)


open MinimumFold (joint jointLeft jointRight jointEq)
variable (τ : Slots 2 m) (Γ : List (Formula m))
variable (c : Symbols) (K : TestPlan m) (code flag : Term 2)

def guardedScan := RootCode.guardThree (c.select K flag).scan

def firstWidth := Term.unary .succ (.unary .succ width)

def seedCheck := c.offer K (language k) τ firstWidth (seedStack z k P τ Γ (initial c)) code

def returnUnder (v : Admissible hypotheses τ launchWidth)
    (hit : ∀ {Ξ : List (Formula 2)}, Proof Ξ (.eq flag .one) →
      Proof Ξ (.eq (checkAt z k P τ Γ c K code).test .one))
    (ok : (frameAt z k P (guardedScan c K flag)).Good hypotheses) :
    HistoryRow (language k) hypotheses launchWidth (stackAt z k P τ Γ (guardedScan c K flag))
      ((c.select K flag).statement K τ) := by
  let s := guardedScan c K flag
  let H := (frameAt z k P s).stack ok v (baseAt z k P s) Γ
  have eq := (frameAt z k P s).stackEq ok v (baseAt z k P s) Γ
  unfold stackAt
  rw [← eq]
  refine c.restricted K (language k) τ launchWidth (stackAt z k P τ Γ (initial c))
    code flag v H (fun h => ⟨hit h,?_⟩)
  rw [show H.tail 0 = _ from eq]
  exact stackTransfer z k P τ Γ (Slot.PortAgreement.protect (scanChoice c K h))

def firstUnder (v : Admissible hypotheses τ firstWidth)
    (hit : ∀ {Ξ : List (Formula 2)}, Proof Ξ (.eq flag .one) →
      Proof Ξ (.eq (seedCheck z k P τ Γ c K code).test .one))
    (ok : (frameAt z k P (guardedScan c K flag)).Good hypotheses) :
    HistoryRow (language k) hypotheses firstWidth (seedStack z k P τ Γ (guardedScan c K flag))
      ((c.select K flag).statement K τ) := by
  let s := guardedScan c K flag
  let H := (frameAt z k P s).stack ok v (seedBase z k P s) Γ
  have eq := (frameAt z k P s).stackEq ok v (seedBase z k P s) Γ
  unfold seedStack
  rw [← eq]
  refine c.restricted K (language k) τ firstWidth (seedStack z k P τ Γ (initial c))
    code flag v H (fun h => ⟨hit h,?_⟩)
  rw [show H.tail 0 = _ from eq]
  exact seedStackTransfer z k P τ Γ (Slot.PortAgreement.protect (scanChoice c K h))

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
