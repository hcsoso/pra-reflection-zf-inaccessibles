import TimeTravelZF.ReplaceComplete
import TimeTravelZF.TripAgreementWidthRule

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

open ObjectWalk.DiagonalRead (accepts widthTest)

def change (e : Proof Δ (.eq x y)) (h : Proof Δ (.eq d k)) (ok : Proof Δ (valid x d)) :
    Proof Δ (valid y k) :=
  (mapOne (course (step rule)) (mapTwo .pairCode e
    (mapTwo .add e (mapTwo .add e h)))).symmEq.eqTrans ok

def cut (ok : Proof Δ (accepts d f)) (l : Proof Δ (valid a d)) (r : Proof Δ (valid b d)) :
    Proof Δ (valid (cutCell f g a b) d) := by
  have op := tag (Δ := Δ) (.numeral 3) 2 f g a b
  have arg := cellArgument (Δ := Δ) (.numeral 3) 2 f g a b
  have pass := (mapTwo widthTest (.refl d) arg).eqTrans ok
  exact closeCell (plain op) (.conjIntro (.conjIntro (other op (by decide)) (other op (by decide)))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro pass (.conjIntro l r))))
      (.conjIntro (other op (by decide)) (.conjIntro (other op (by decide)) (other op (by decide))))))

def cutParts (ok : Proof Δ (valid (cutCell f g a b) d)) :
    Proof Δ (.conj (accepts d f) (.conj (valid a d) (valid b d))) := by
  have h := Proof.impElim (.conjLeft (.conjRight (openCell ok))) (tag _ _ _ _ _ _)
  exact .conjIntro ((mapTwo widthTest (.refl d) (cellArgument _ 2 f g a b).symmEq).eqTrans
    (.conjLeft h)) (.conjRight h)

def atCut (ok : Proof Δ (valid x d)) (en : Proof Δ (enabled cutRule Replace.scanner x g)) :
    Proof Δ (.conj (accepts d (argument x)) (.conj (valid (lhs x) d) (valid (rhs x) d))) := by
  have info := cutElim (rule := Replace.scanner) (x := x) (g := g) (.conjLeft en) (.conjRight en)
  exact cutParts (change (.conjLeft info) (.refl d) ok)

def underCut (g : Term n) (ok : Proof Δ (valid x d)) :
    Proof Δ (.imp (enabled cutRule Replace.scanner x g) (accepts d (argument x))) :=
  .impIntro (.conjLeft (atCut (PRA.under _ ok) (.logical (.premise .zero))))
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
