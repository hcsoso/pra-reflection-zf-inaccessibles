import TimeTravelZF.MatrixRawRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def negative (h : Paths q) (prev : Proof Δ (rawAt q l (triple x y b a))) :
    Proof Δ (rawAt q (.binary Source.Matrix.negative (state x y (negCode a) (negCode b)) l)
      (triple x y (negCode a) (negCode b))) := by
  let xs := call x y (negCode a) (negCode b) l
  have body := (moreEq (secondFormula (Δ := Δ) x y (negCode a) (negCode b) l)).eqTrans (tailEq _ _)
  have neg := unaryComp (Source.render templates) _ xs body
  have ctx := contextEq (Δ := Δ) x y (negCode a) (negCode b) l
  refine flip (p := Source.Matrix.child) h neg ctx ?_ ?_
    (transport (mapOne lowerCode (childEq x y (negCode a) (negCode b) l)) (.refl _) prev)
  · exact memTransport (.refl _) (mapTwo .nodeCode (.refl _) (renderNeg b).symmEq)
      (presentTail _ (presentTail _ (presentHead _ _)))
  · exact includeThree (presentTail _ (presentHead _ _)) (presentHead _ _)
      (presentTail _ (presentTail _ (memTransport (.refl _) (renderNeg a).symmEq (presentHead _ _))))

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
