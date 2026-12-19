import TimeTravelZF.TripAgreementWidthUnary

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

open Inputs Lowering

def scopedLeaf {j : Nat} (h : Proof Δ (payload (Separate.Leaf.cell j f g) d))
    (kind : j = 18 ∨ j = 19) : Proof Δ (valid (Separate.Leaf.cell j f g) d) := by
  have op := tag (Δ := Δ) .zero j f g .zero .zero
  exact closeCell h (.conjIntro (.conjIntro (other op (by omega)) (other op (by omega))) (.conjIntro (other op (by omega))
    (.conjIntro (other op (by omega)) (.conjIntro (other op (by omega)) (other op (by omega))))))

def insertEq (a b c g : Term n) :
    Proof Δ (.eq (snd (snd (argument (Separate.Leaf.cell 18 (pair a (pair b c)) g)))) c) := by
  have e := cellArgument (Δ := Δ) .zero 18 (pair a (pair b c)) g .zero .zero
  exact (mapOne .rightCode ((mapOne .rightCode e).eqTrans (pairFields.right _ _))).eqTrans
    (pairFields.right _ _)

def insertLeaf (a b g : Term n) (sc : Proof Δ (fitsAt (.unary .succ d) c)) :
    Proof Δ (valid (Separate.Leaf.cell 18 (pair a (pair b c)) g) d) := by
  have e := insertEq (Δ := Δ) a b c g
  have op := tag (Δ := Δ) .zero 18 (pair a (pair b c)) g .zero .zero
  exact scopedLeaf (.conjIntro (.impIntro (PRA.under _ (Match.fitMove e.symmEq sc)))
    (other op (by decide))) (.inl rfl)

def insertPart (ok : Proof Δ (valid (Separate.Leaf.cell 18 (pair a (pair b c)) g) d)) :
    Proof Δ (fitsAt (.unary .succ d) c) :=
  Match.fitMove (insertEq a b c g) (.impElim (.conjLeft (payloadAt ok)) (tag _ _ _ _ _ _))

def collectLeaf (g : Term n) (live : Proof Δ (Internal.lower d (.unary .succ a)))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ d)) c)) :
    Proof Δ (valid (Separate.Leaf.cell 19 (pair a c) g) d) := by
  have e := cellArgument (Δ := Δ) .zero 19 (pair a c) g .zero .zero
  have l := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have op := tag (Δ := Δ) .zero 19 (pair a c) g .zero .zero
  have slot := replaceBound (.refl _) (mapOne .succ l.symmEq) live
  exact scopedLeaf (.conjIntro (other op (by decide))
    (.impIntro (PRA.under _ (.conjIntro slot (Match.fitMove r.symmEq sc))))) (.inr rfl)

def collectPart (ok : Proof Δ (valid (Separate.Leaf.cell 19 (pair a c) g) d)) :
    Proof Δ (.conj (Internal.lower d (.unary .succ a))
      (fitsAt (.unary .succ (.unary .succ d)) c)) := by
  have e := cellArgument (Δ := Δ) .zero 19 (pair a c) g .zero .zero
  have l := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have h := Proof.impElim (.conjRight (payloadAt ok)) (tag _ _ _ _ _ _)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ l) (.conjLeft h))
    (Match.fitMove r (.conjRight h))
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
