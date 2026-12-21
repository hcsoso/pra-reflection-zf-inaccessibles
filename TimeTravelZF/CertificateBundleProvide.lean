import TimeTravelZF.CertificateBundleConsumer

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

def fourArgs (xs : Fin m → Term n) := nextArgs (nextArgs (nextArgs (nextArgs xs)))
def fourWidth (w : Term n) := Term.unary .succ (.unary .succ (.unary .succ (.unary .succ w)))
def fourGoal (a : Term n) := raisedGoal (raisedGoal (raisedGoal (raisedGoal a)))
def fourTail (g : Term n) := outerCtx (outerCtx (outerCtx (outerCtx g)))
def fourCtx (a g : Term n) := cons (fourGoal a) (fourTail g)

def fourValid (v : ∀ i, Proof Δ (expression w (xs i))) :
    ∀ i, Proof Δ (expression (fourWidth w) (fourArgs xs i)) :=
  nextValid (nextValid (nextValid (nextValid v)))

def fourEnv (ctx : Proof Δ (envOk w (cons a g))) :
    Proof Δ (envOk (fourWidth w) (fourCtx a g)) :=
  nextEnv (nextEnv (nextEnv (nextEnv ctx)))

namespace Family

def inside (A : Family Δ (m+4)) (xs : Fin m → Term n) (a g : Term n) :=
  cons (A.atArgs (fourArgs xs)) (fourCtx a g)

def insideOk (A : Family Δ (m+4)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ctx : Proof Δ (envOk w (cons a g))) :
    Proof Δ (envOk (fourWidth w) (A.inside xs a g)) :=
  extendEnv (A.valid (directValid (fourValid v))) (fourEnv ctx)

def delivered (A : Family Δ (m+4)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ctx : Proof Δ (envOk w (cons a g))) :
    Row Δ (fourWidth w) (A.inside xs a g) (A.atArgs (fourArgs xs)) :=
  ⟨_,premise (fourEnv ctx) (A.valid (directValid (fourValid v)))⟩

def provide (A : Family Δ (m+4)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ctx : Proof Δ (envOk w (cons a g)))
    (bad : HistoryRow L Δ (fourWidth w) (A.inside xs a g) bottom) :
    HistoryRow L Δ w (cons a g) (A.consumer.atArgs xs) := by
  have c₁ := nextEnv ctx
  have c₂ := nextEnv c₁
  have c₃ := nextEnv c₂
  have v₁ := nextValid v
  have v₂ := nextValid v₁
  have v₃ := nextValid v₂
  let r := A.deny.generalizeAt c₃ v₃ bad.discharge
  let s := A.deny.every.generalizeAt c₂ v₂ r
  let t := A.deny.every.every.generalizeAt c₁ v₁ s
  exact A.deny.every.every.every.generalizeAt ctx v t

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
