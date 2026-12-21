import TimeTravelZF.CertificateBundleCarry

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

def fixedTail (P : Family Δ (m+1))
    (ok : ∀ u, Proof Δ (well (.unary .succ u) a)) : Family Δ m where
  code σ := bind (arrow (P.code (extend σ)) a)
  valid v := allOk (arrowOk (P.valid v.up) (ok _))
  move {r c σ τ} h :=
    (r.binder 3 (by decide) (.numeral c) _).eqTrans (mapTwo .nodeCode (.refl _)
      ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans (pairMove 3 (P.move h.push)
        (Inert.fixedForm r (ok (.numeral c))))))
  align l r h := mapTwo .nodeCode (.refl _) (pairMove 3
    (P.align l.push r.push (Alignment.beneath l r h)) (.refl _))

open JournalExtension (memberMove book)
variable {p : Term n}

def records (hp : ∀ u, Proof Δ (well (.unary .succ u) p))
    (ha : ∀ u, Proof Δ (well (.unary .succ u) a)) : Family Δ 1 :=
  (plain (TreeScan.Travel.mem (.var 1) (.var 0))).fixedTail
    (fun u => arrowOk (hp u) (ha u))

def recordsAt (hp : ∀ u, Proof Δ (well (.unary .succ u) p))
    (ha : ∀ u, Proof Δ (well (.unary .succ u) a))
    {ξ : Slots n 1} (v : Stable Δ ξ) :
    Proof Δ (.eq ((records hp ha).code ξ) (book (ξ 0 0) p a)) := by
  have eq : Proof Δ (.eq (ξ 1 0) (up (ξ 0 0))) :=
    (v.shift 0 0 (Nat.le_refl _) 0).symmEq.eqTrans (Walk.Action.shiftTerm _ _).symmEq
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (memberMove eq) (.refl _))

theorem selectAt (A : Family Δ j) (f : Fin j → Fin m) (u : Fin m → Term n) :
    (A.select f).atArgs u = A.atArgs (fun i => u (f i)) := by
  have e : (fun d i => direct u d (f i)) = direct (fun i => u (f i)) := by
    funext d i
    cases d <;> rfl
  exact congrArg A.code e

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
