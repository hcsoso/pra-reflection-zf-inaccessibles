
import TimeTravelZF.CertificateSessionMinimumJointStacks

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

variable {n : Nat} (c : Symbols) (K : TestPlan m) (J : TestPlan n)

theorem sameSelection (flag : Term 2) (w : K.width = J.width)
    (b : K.backup = J.backup) (u : K.menu = J.menu) :
    c.select K flag = c.select J flag := by
  cases K
  cases J
  dsimp only at w b u
  subst_vars
  rfl

variable (τ : Slots 2 m) (Γ : List (Formula m)) (r : Term 2)
variable (σ : Slots 2 n) (Λ : List (Formula n)) (s : Term 2)

def commonFlag := joint (checkAt z k P τ Γ c K r).test (seedCheck z k P σ Λ c J s).test

/-- Use one scanner and menu at the two different widths.
    If either proposal is rejected both proofs take their safe branch. -/
def simultaneous (w : K.width = J.width)
    (b : K.backup = J.backup) (u : K.menu = J.menu)
    (v : Admissible hypotheses τ launchWidth) (a : Admissible hypotheses σ firstWidth)
    (ok : (frameAt z k P (guardedScan c K (commonFlag z k P c K J τ Γ r σ Λ s))).Good hypotheses) :
    let flag := commonFlag z k P c K J τ Γ r σ Λ s
    let T := c.select K flag
    let scan := RootCode.guardThree T.scan
    HistoryRow (language k) hypotheses launchWidth (stackAt z k P τ Γ scan) (T.statement K τ) ×
    HistoryRow (language k) hypotheses firstWidth (seedStack z k P σ Λ scan) (T.statement J σ) := by
  let f := commonFlag z k P c K J τ Γ r σ Λ s
  refine ⟨returnUnder z k P τ Γ c K r f v (fun h => jointLeft h) ok,?_⟩
  have e := sameSelection c K J f w b u
  change HistoryRow (language k) hypotheses firstWidth (seedStack z k P σ Λ (RootCode.guardThree (c.select K f).scan))
    ((c.select K f).statement J σ)
  change (frameAt z k P (RootCode.guardThree (c.select K f).scan)).Good hypotheses at ok
  rw [e] at ok ⊢
  exact firstUnder z k P σ Λ c J s f a (fun h => jointRight h) ok

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
