import TimeTravelZF.CertificateBundleSelect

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
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (pairLaw)

def join (A B : Family Δ m) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i)))
    (l : HistoryRow L Δ w g (A.atArgs xs)) (r : HistoryRow L Δ w g (B.atArgs xs)) :
    HistoryRow L Δ w g ((A.pair B).atArgs xs) :=
  (((pairLaw ctx (A.valid (directValid v)) (B.valid (directValid v))).history L).apply l).apply r

def parts (A B : Family Δ m) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) (h : Row Δ w g ((A.pair B).atArgs xs)) :
    Row Δ w g (A.atArgs xs) × Row Δ w g (B.atArgs xs) :=
  ⟨Row.left ctx (A.valid (directValid v)) h,Row.right ctx (B.valid (directValid v)) h⟩

def raiseFour (A : Family Δ m) (v : ∀ i, Proof Δ (expression w (xs i))) :
    Proof Δ (.eq (fourGoal (A.atArgs xs))
      (A.atArgs (shifted (shifted (shifted (shifted xs)))))) := by
  have one := A.raise v
  have two := (mapTwo Shift.form one (.refl .zero)).eqTrans (A.raise (shiftOk v))
  have three := (mapTwo Shift.form two (.refl .zero)).eqTrans (A.raise (shiftOk (shiftOk v)))
  exact (mapTwo Shift.form three (.refl .zero)).eqTrans (A.raise (shiftOk (shiftOk (shiftOk v))))

def carried (A : Family Δ (m+4)) (B : Family Δ j) (v : ∀ i, Proof Δ (expression w (xs i)))
    {u : Fin j → Term n} (h : ∀ i, Proof Δ (expression w (u i)))
    (ctx : Proof Δ (envOk w (cons (B.atArgs u) g))) :
    Row Δ (fourWidth w) (A.inside xs (B.atArgs u) g)
      (B.atArgs (shifted (shifted (shifted (shifted u))))) := by
  have s := A.insideOk v ctx
  have ok := Lifting.weaken (Lifting.weaken (Lifting.weaken (Lifting.weaken
    (B.valid (directValid h)))))
  exact Row.cast ⟨_,underPrefix (g := fourTail g) [A.atArgs (fourArgs xs)] s ok⟩ (B.raiseFour h)

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
