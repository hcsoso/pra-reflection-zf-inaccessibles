import TimeTravelZF.CertificateSessionSeedStall
import TimeTravelZF.CertificateLaunchBranch
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (pairMove)
open Inaccessible.Induction
variable {Δ : List (Formula 2)} {x y : Term 2}
set_option maxHeartbeats 650000
set_option pp.maxSteps 80

namespace LaunchLog

open Slot.Launch (Symbols TestPlan)
open Slot (Ports)
variable {m : Nat}


open Pattern (Slots)
variable (z : Fields) (k : Nat) (P : Ports)

def deniedSeed (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Assembly.neg ((revise z x).initial k (z.predecessor k)))
      (Assembly.neg ((revise z y).initial k (z.predecessor k)))) :=
  pairMove 3 (mapTwo .nodeCode (.refl (.numeral 5)) (pairMove 2 (.refl _)
    (pairMove 2 (.refl _) (property z k e)))) (.refl _)

def launchTail (e : Proof Δ (.eq x y)) (d : Nat) :
    Proof Δ (.eq (((revise z x).launching k).tail d) (((revise z y).launching k).tail d)) := by
  cases d with
  | zero => exact mapTwo .nodeCode (deniedSeed z k e) (.refl _)
  | succ d => exact mapTwo .nodeCode (raised (deniedSeed z k e) (d+1)) (.refl _)

def seedBase (s : Term 2) := ((journalAt z k P s).launching k).up.up

def seedFile (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq ((seedBase z k P x).tail 0)
      ((seedBase z k P y).tail 0)) :=
  launchTail z k (file z k P e) 2

variable (τ : Slots 2 m) (Γ : List (Formula m))

def seedStack (s : Term 2) :=
  (frameAt z k P s).language.stack τ ((seedBase z k P s).tail 0) Γ

def seedStackTransfer (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (seedStack z k P τ Γ x) (seedStack z k P τ Γ y)) :=
  ((Slot.PortAgreement.installed P e).frame z k).context τ τ (fun _ _ => .refl _)
    (seedFile z k P e) Γ

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
