import TimeTravelZF.CertificateBundleDepth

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
def atArgs (A : Family Δ m) (xs : Fin m → Term n) := A.code (direct xs)

def raise (A : Family Δ m) (v : ∀ i, Proof Δ (expression w (xs i))) :
    Proof Δ (.eq (raisedGoal (A.atArgs xs)) (A.atArgs (shifted xs))) :=
  A.move (shifting (directValid v).stable (directValid (shiftOk v)).stable (fun _ => .refl _))

def instantiate (A : Family Δ (m+1)) (v : ∀ i, Proof Δ (expression w (xs i)))
    (ht : Proof Δ (expression w t)) :
    Proof Δ (.eq (instanceOf (A.code (extend (direct xs))) t) (A.atArgs (front t xs))) :=
  (Action.instanceEq _ _).eqTrans (A.move
    (opening (directValid v).stable (directValid (frontOk ht v)).stable (fun _ => .refl _)))

def applyAt (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) (ht : Proof Δ (expression w t))
    (h : Row Δ w g (A.every.atArgs xs)) : Row Δ w g (A.atArgs (front t xs)) := by
  have ok := A.valid (directValid v).up
  exact Row.cast ⟨_,specializeRow ctx (Instancing.preserves ok ht) ht h.check⟩
    (A.instantiate v ht)

def freshBody (A : Family Δ (m+1)) (v : ∀ i, Proof Δ (expression w (xs i))) :
    Proof Δ (.eq (A.code (extend (direct xs))) (A.atArgs (front fresh (shifted xs)))) := by
  have l := (directValid v).stable
  refine A.align l.push (directValid (frontOk (freshOk w) (shiftOk v))).stable ?_
  intro i
  refine Fin.cases (.refl _) (fun j => ?_) i
  exact (l.shift 0 0 (by decide) j).symmEq.eqTrans (Action.shiftTerm _ _).symmEq

def introduce (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i)))
    (h : Row Δ (.unary .succ w) (outerCtx g) (A.atArgs (front fresh (shifted xs)))) :
    Row Δ w g (A.every.atArgs xs) :=
  ⟨_,everyRow ctx (A.valid (directValid v).up) (h.cast (A.freshBody v).symmEq).check⟩

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
