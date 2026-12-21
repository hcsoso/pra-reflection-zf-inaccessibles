import TimeTravelZF.CertificateBundleProvide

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
def select (A : Family Δ j) (f : Fin j → Fin m) : Family Δ m where
  code σ := A.code (fun d i => σ d (f i))
  valid v := A.valid ⟨fun d i => v.valid d (f i),
    ⟨fun d b h i => v.stable.shift d b h (f i),
     fun d b h i t => v.stable.subst d b h (f i) t⟩⟩
  move h := A.move (fun d i => h d (f i))
  align l r h := A.align
    ⟨fun d b e i => l.shift d b e (f i),fun d b e i t => l.subst d b e (f i) t⟩
    ⟨fun d b e i => r.shift d b e (f i),fun d b e i t => r.subst d b e (f i) t⟩ (fun i => h (f i))

def atSelect (A : Family Δ j) (f : Fin j → Fin m) (v : ∀ i, Proof Δ (expression w (xs i))) :
    Proof Δ (.eq ((A.select f).atArgs xs) (A.atArgs (fun i => xs (f i)))) :=
  A.align
    (σ := fun d i => direct xs d (f i))
    ⟨fun d b e i => (directValid v).stable.shift d b e (f i),
      fun d b e i t => (directValid v).stable.subst d b e (f i) t⟩
    (directValid (xs := fun i => xs (f i)) (fun i => v (f i))).stable (fun _ => .refl _)

def withAnswer (P Q : Family Δ (m+1))
    (ok : ∀ u, Proof Δ (well (.unary .succ u) a)) : Family Δ m where
  code σ := bind (arrow (P.code (extend σ)) (arrow (Q.code (extend σ)) a))
  valid v := allOk (arrowOk (P.valid v.up) (arrowOk (Q.valid v.up) (ok _)))
  move {r c σ τ} h :=
    (r.binder 3 (by decide) (.numeral c) _).eqTrans (mapTwo .nodeCode (.refl _)
      ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans (pairMove 3 (P.move h.push)
        ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans (pairMove 3 (Q.move h.push)
          (Inert.fixedForm r (ok (.numeral c))))))))
  align l r h := mapTwo .nodeCode (.refl _) (pairMove 3
    (P.align l.push r.push (Alignment.beneath l r h)) (pairMove 3
      (Q.align l.push r.push (Alignment.beneath l r h)) (.refl _)))

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
