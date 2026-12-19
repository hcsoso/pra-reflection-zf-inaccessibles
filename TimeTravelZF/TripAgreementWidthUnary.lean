import TimeTravelZF.TripAgreementWidthCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

def keep (child : Proof Δ (valid a d)) :
    Proof Δ (valid (unaryCell 1 f g a) d) := by
  have op := tag (Δ := Δ) .one 1 f g a .zero
  exact closeCell (plain op) (.conjIntro (.conjIntro (.impIntro (PRA.under _ child)) (other op (by decide)))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (other op (by decide))))))

def keepPart (ok : Proof Δ (valid (unaryCell 1 f g a) d)) :
    Proof Δ (valid a d) := by
  have h := Proof.impElim (.conjLeft (.conjLeft (openCell ok))) (tag _ _ _ _ _ _)
  exact h

def numberWitness (child : Proof Δ (valid a d)) :
    Proof Δ (valid (unaryCell 8 f g a) d) := by
  have op := tag (Δ := Δ) .one 8 f g a .zero
  exact closeCell (plain op) (.conjIntro (.conjIntro (other op (by decide)) (.impIntro (PRA.under _ child)))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (other op (by decide))))))

def numberWitnessPart (ok : Proof Δ (valid (unaryCell 8 f g a) d)) :
    Proof Δ (valid a d) := by
  have h := Proof.impElim (.conjRight (.conjLeft (openCell ok))) (tag _ _ _ _ _ _)
  exact h

def unpack (child : Proof Δ (valid a d)) :
    Proof Δ (valid (unaryCell 3 f g a) d) := by
  have op := tag (Δ := Δ) .one 3 f g a .zero
  exact closeCell (plain op) (.conjIntro (.conjIntro (other op (by decide)) (other op (by decide)))
      (.conjIntro (other op (by decide))
      (.conjIntro (.impIntro (PRA.under _ child))
      (.conjIntro (other op (by decide))
      (other op (by decide))))))

def unpackPart (ok : Proof Δ (valid (unaryCell 3 f g a) d)) :
    Proof Δ (valid a d) := by
  have h := Proof.impElim (.conjLeft (.conjRight (.conjRight (openCell ok)))) (tag _ _ _ _ _ _)
  exact h

def witness (child : Proof Δ (valid a (.unary .succ d))) :
    Proof Δ (valid (unaryCell 6 f g a) d) := by
  have op := tag (Δ := Δ) .one 6 f g a .zero
  exact closeCell (plain op) (.conjIntro (.conjIntro (other op (by decide)) (other op (by decide)))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (.conjIntro (.impIntro (PRA.under _ child))
      (other op (by decide))))))

def witnessPart (ok : Proof Δ (valid (unaryCell 6 f g a) d)) :
    Proof Δ (valid a (.unary .succ d)) := by
  have h := Proof.impElim (.conjLeft (.conjRight (.conjRight (.conjRight (openCell ok))))) (tag _ _ _ _ _ _)
  exact h

def instanceAt (child : Proof Δ (Internal.lower d (.unary .succ (snd f)))) :
    Proof Δ (valid (unaryCell 7 f g a) d) := by
  have op := tag (Δ := Δ) .one 7 f g a .zero
  have arg := cellArgument (Δ := Δ) .one 7 f g a .zero
  have bound := replaceBound (.refl d) (mapOne .succ (mapOne .rightCode arg.symmEq)) child
  exact closeCell (plain op) (.conjIntro (.conjIntro (other op (by decide)) (other op (by decide)))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (.conjIntro (other op (by decide))
      (.impIntro (PRA.under _ bound))))))

def instanceAtPart (ok : Proof Δ (valid (unaryCell 7 f g a) d)) :
    Proof Δ (Internal.lower d (.unary .succ (snd f))) := by
  have h := Proof.impElim (.conjRight (.conjRight (.conjRight (.conjRight (openCell ok))))) (tag _ _ _ _ _ _)
  exact replaceBound (.refl d) (mapOne .succ (mapOne .rightCode (cellArgument _ 7 f g a .zero))) h

def terminal {j : Nat} (s f g a b d : Term n)
    (h1 : j ≠ 1) (h2 : j ≠ 2) (h3 : j ≠ 3) (h6 : j ≠ 6) (h7 : j ≠ 7)
    (h18 : j ≠ 18 := by decide) (h19 : j ≠ 19 := by decide) (h8 : j ≠ 8 := by decide) :
    Proof Δ (valid (Stock.cellTerm s (tagTerm j f) g a b) d) := by
  have op := tag (Δ := Δ) s j f g a b
  exact closeCell (plain op h18 h19) (.conjIntro (.conjIntro (other op h1) (other op h8)) (.conjIntro (other op h2)
    (.conjIntro (other op h3) (.conjIntro (other op h6) (other op h7)))))
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
