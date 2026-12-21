import TimeTravelZF.CertificateBundleBinder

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

open ClaimCode.Path (shiftEnv)

def nextArgs (xs : Fin m → Term n) := front fresh (shifted xs)
def nextValid (v : ∀ i, Proof Δ (expression w (xs i))) :
    ∀ i, Proof Δ (expression (.unary .succ w) (nextArgs xs i)) :=
  frontOk (freshOk w) (shiftOk v)

def nextEnv (ctx : Proof Δ (envOk w (cons a g))) :
    Proof Δ (envOk (.unary .succ w) (cons (raisedGoal a) (outerCtx g))) :=
  (mapTwo Context.valid (extendShift a g).symmEq (.refl _)).eqTrans (shiftEnv ctx)

namespace Family

def generalizeAt (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w (cons a g)))
    (v : ∀ i, Proof Δ (expression w (xs i)))
    (h : HistoryRow L Δ (.unary .succ w) (cons (raisedGoal a) (outerCtx g))
      (A.atArgs (nextArgs xs))) :
    HistoryRow L Δ w (cons a g) (A.every.atArgs xs) :=
  HistoryRow.general ctx ((h.cast (A.freshBody v).symmEq).context (extendShift a g).symmEq)

def deny (A : Family Δ m) := A.imply (plain .falsum)
def consumer (A : Family Δ (m+4)) : Family Δ m := A.deny.every.every.every.every
def fill (xs : Fin m → Term n) (l s x c : Term n) :=
  front c (front x (front s (front l xs)))

variable {l s x u : Term n}
def fillOk (v : ∀ i, Proof Δ (expression w (xs i)))
    (hl : Proof Δ (expression w l)) (hs : Proof Δ (expression w s))
    (hx : Proof Δ (expression w x)) (hu : Proof Δ (expression w u)) :
    ∀ i, Proof Δ (expression w (fill xs l s x u i)) :=
  frontOk hu (frontOk hx (frontOk hs (frontOk hl v)))

def specializeFour (A : Family Δ (m+4)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i)))
    (hl : Proof Δ (expression w l)) (hs : Proof Δ (expression w s))
    (hx : Proof Δ (expression w x)) (hu : Proof Δ (expression w u))
    (h : Row Δ w g (A.consumer.atArgs xs)) :
    Row Δ w g (Assembly.neg (A.atArgs (fill xs l s x u))) := by
  let a := A.deny.every.every.every.applyAt ctx v hl h
  let b := A.deny.every.every.applyAt ctx (frontOk hl v) hs a
  let d := A.deny.applyAt ctx (frontOk hx (frontOk hs (frontOk hl v))) hu
  exact d (A.deny.every.applyAt ctx (frontOk hs (frontOk hl v)) hx b)

def consume (A : Family Δ (m+4)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i)))
    (hl : Proof Δ (expression w l)) (hs : Proof Δ (expression w s))
    (hx : Proof Δ (expression w x)) (hu : Proof Δ (expression w u))
    (h : Row Δ w g (A.consumer.atArgs xs))
    (data : HistoryRow L Δ w g (A.atArgs (fill xs l s x u))) :
    HistoryRow L Δ w g bottom :=
  ((A.specializeFour ctx v hl hs hx hu h).history L).apply data

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
