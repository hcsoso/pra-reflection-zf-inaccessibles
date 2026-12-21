import TimeTravelZF.CertificateFamilyAlong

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


def packAt (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) (arg : Proof Δ (expression w t))
    (h : Row Δ w g (A.atArgs (front t xs))) :
    Row Δ w g (A.someValue.atArgs xs) :=
  ⟨_,packRow ctx (A.valid (directValid v).up) arg (h.cast (A.instantiate v arg).symmEq).check⟩

def substituteAt (A : Family Δ (m+1)) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) {x y : Term n}
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y))
    (e : Row Δ w g (equals x y)) (h : Row Δ w g (A.atArgs (front x xs))) :
    Row Δ w g (A.atArgs (front y xs)) := by
  let ok := A.valid (directValid v).up
  let src := h.cast (A.instantiate v hx).symmEq
  exact Row.cast ⟨_,replaceRow ctx ok (Instancing.preserves ok hy) e.check src.check⟩
    (A.instantiate v hy)

open JournalExtension (book)
def moveBook {p x y : Term n}
    (hp : ∀ u, Proof Δ (well (.unary .succ u) p))
    (ha : ∀ u, Proof Δ (well (.unary .succ u) a))
    (ctx : Proof Δ (envOk w g))
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y))
    (e : Row Δ w g (equals x y)) (src : Row Δ w g (book x p a)) :
    Row Δ w g (book y p a) := by
  have v : ∀ i, Proof Δ (expression w (Fin.elim0 i)) := fun i => Fin.elim0 i
  have l := recordsAt hp ha (directValid (frontOk hx v)).stable
  have r := recordsAt hp ha (directValid (frontOk hy v)).stable
  exact ((records hp ha).substituteAt ctx v hx hy e (src.cast l.symmEq)).cast r

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle