import TimeTravelZF.CertificateDestinationParts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}

namespace Family


def forbid (A : Family Δ (m+8)) := A.consumer.every.every.every.every

def eight (A : Family Δ (m+8)) (xs : Fin m → Term n) (a g : Term n) :=
  A.inside (fourArgs xs) (fourGoal a) (fourTail g)

def eightOk (A : Family Δ (m+8)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ctx : Proof Δ (envOk w (cons a g))) :
    Proof Δ (envOk (fourWidth (fourWidth w)) (A.eight xs a g)) :=
  A.insideOk (fourValid v) (fourEnv ctx)

def eightData (A : Family Δ (m+8)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ctx : Proof Δ (envOk w (cons a g))) :
    Row Δ (fourWidth (fourWidth w)) (A.eight xs a g) (A.atArgs (fourArgs (fourArgs xs))) :=
  A.delivered (fourValid v) (fourEnv ctx)

def excludeEight (A : Family Δ (m+8)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ctx : Proof Δ (envOk w (cons a g)))
    (h : HistoryRow L Δ (fourWidth (fourWidth w)) (A.eight xs a g) bottom) :
    HistoryRow L Δ w (cons a g) (A.forbid.atArgs xs) := by
  let h₄ := A.provide (fourValid v) (fourEnv ctx) h
  let h₃ := A.consumer.generalizeAt (nextEnv (nextEnv (nextEnv ctx)))
    (nextValid (nextValid (nextValid v))) h₄
  let h₂ := A.consumer.every.generalizeAt (nextEnv (nextEnv ctx)) (nextValid (nextValid v)) h₃
  let h₁ := A.consumer.every.every.generalizeAt (nextEnv ctx) (nextValid v) h₂
  exact A.consumer.every.every.every.generalizeAt ctx v h₁

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle