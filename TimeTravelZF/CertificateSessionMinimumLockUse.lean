import TimeTravelZF.CertificateSessionMinimumLock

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

open MinimumFold (locked unlock)
variable {n : Nat} (c : Symbols) (K : TestPlan m)
variable (τ : Slots 2 m) (Γ : List (Formula m)) (r : Term 2)
variable (σ : Slots 2 m) (Λ : List (Formula m)) (s : Term 2)

def protectedCode := locked (language k) (seedCheck z k P σ Λ c K s).test r

def firstLocked (a : Admissible hypotheses σ firstWidth)
    (ok : let code := protectedCode z k P c K r σ Λ s
          (frameAt z k P (active z k P τ Γ c K code)).Good hypotheses) :
    let code := protectedCode z k P c K r σ Λ s
    let T := chosen z k P τ Γ c K code
    HistoryRow (language k) hypotheses firstWidth (seedStack z k P σ Λ (active z k P τ Γ c K code))
      (T.statement K σ) := by
  let code := protectedCode z k P c K r σ Λ s
  let p := checkAt z k P τ Γ c K code
  refine firstUnder z k P σ Λ c K s p.test a (fun h => ?_) ok
  exact unlock (L := language k) (w := .unary .succ (FamilyCode.inner width))
    (flag := (seedCheck z k P σ Λ c K s).test) (code := r)
    (g := stackAt z k P τ Γ (initial c)) (a := c.statement K τ) (p.take h).check

theorem protectedEq {ρ : Fin 2 → Nat}
    (accept : let q := seedCheck z k P σ Λ c K s
              Pattern.eval ρ q.observed = Pattern.eval ρ q.expected) :
    Pattern.eval ρ (protectedCode z k P c K r σ Λ s) = Pattern.eval ρ r :=
  RootCode.guarded ρ _ _ ((seedCheck z k P σ Λ c K s).accepted accept)

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
