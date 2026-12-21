import TimeTravelZF.CertificateFamilySubstitute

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


def packLaw (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) (arg : Proof Δ (expression w t)) :
    Row Δ w g (arrow (A.atArgs (front t xs)) (A.someValue.atArgs xs)) := by
  have ok := A.valid (directValid (frontOk arg v))
  let h := A.packAt (extendEnv ok ctx) v arg ⟨_,premise ctx ok⟩
  exact ⟨_,introArithmetic ctx ok (A.someValue.valid (directValid v)) h.check⟩

def packHistory (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) (arg : Proof Δ (expression w t))
    (src : HistoryRow L Δ w g (A.atArgs (front t xs))) :
    HistoryRow L Δ w g (A.someValue.atArgs xs) :=
  ((A.packLaw ctx v arg).history L).apply src

def transportLaw (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) {x y : Term n}
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y)) :
    Row Δ w g (arrow (equals x y) (arrow (A.atArgs (front x xs)) (A.atArgs (front y xs)))) := by
  have e := equalsOk hx hy
  have l := A.valid (directValid (frontOk hx v))
  have h := A.valid (directValid (frontOk hy v))
  have c := extendEnv e ctx
  have u := extendEnv l c
  let q := A.substituteAt u v hx hy ⟨_,underPrefix (g := g) [A.atArgs (front x xs)] u e⟩
    ⟨_,premise c l⟩
  exact ⟨_,introArithmetic ctx e (arrowOk l h) (introArithmetic c l h q.check)⟩

def transportHistory (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) {x y : Term n}
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y))
    (e : HistoryRow L Δ w g (equals x y))
    (h : HistoryRow L Δ w g (A.atArgs (front x xs))) :
    HistoryRow L Δ w g (A.atArgs (front y xs)) :=
  (((A.transportLaw ctx v hx hy).history L).apply e).apply h

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle