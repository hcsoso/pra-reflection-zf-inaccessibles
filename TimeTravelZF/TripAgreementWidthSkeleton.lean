import TimeTravelZF.TripAgreementWidthSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open Source.Skeleton (formP)
open Separate (seed)
open ObjectWalk.DiagonalRead (accepts widthTest)
open Lowering ZF.Bisimulation

def recodeForm (eq : Proof Δ (.eq f g)) (ok : Proof Δ (accepts d g)) :
    Proof Δ (accepts d f) :=
  (mapTwo widthTest (.refl _) eq).eqTrans ok

def skeletonWidth {d : Term n} {m : Nat} (sc : Proof Δ (fitsAt k a))
    (room : Proof Δ (Internal.lower d (Raise.plus k m)))
    (slots : Proof Δ (Internal.lower d (.numeral (1+m))))
    (A : F) (fit : A.obj ≤ 1+m) :
    Proof Δ (accepts d (.binary (formP seed m A) a b)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  have atom : ∀ B : F, B.obj ≤ 1+m → Proof Δ (accepts d (.binary (Source.Quote.form B) a b)) :=
    fun B H => recodeForm (Stock.formClosed B) (quotedForm B H slots)
  cases A
  case eq j l =>
    simp only [F.obj] at fit
    exact holeWidth (j := j) (m := m) (by omega) sc
      (show Proof Δ (.eq (.app (.proj 0) xs) a) from .equation (.proj 0 xs)) room
  case neg A =>
    exact recodeForm (fixedEq 8 (Proof.refl (.app (formP seed m A) xs)))
      (ObjectWalk.DiagonalRead.deny (skeletonWidth sc room slots A fit))
  case conj A B =>
    simp only [F.obj] at fit
    exact recodeForm (fixedEq 9 (binaryComp .pairCode (formP seed m A) (formP seed m B) xs
      (.refl _) (.refl _))) (ObjectWalk.DiagonalRead.join
        (skeletonWidth sc room slots A (by omega)) (skeletonWidth sc room slots B (by omega)))
  case ex A =>
    simp only [F.obj] at fit
    have next : Proof Δ (Internal.lower (.unary .succ d) (Raise.plus k (m+1))) :=
      replaceBound (.refl _) (addSucc k (.numeral m)).symmEq (incBound room)
    exact recodeForm (fixedEq 10 (Proof.refl (.app (formP seed (m+1) A) xs)))
      (Capped.closeBinder (skeletonWidth (m := m+1) sc next (incBound slots) A (by omega)))
  case exN A =>
    exact recodeForm (fixedEq 11 (Proof.refl (.app (formP seed m A) xs)))
      (ObjectWalk.DiagonalRead.write (ObjectWalk.Pass.quantifyNumber
        (ObjectWalk.DiagonalRead.read (skeletonWidth sc room slots A fit))))
  all_goals exact atom _ fit

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
