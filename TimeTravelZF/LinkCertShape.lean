import TimeTravelZF.LinkCertChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def signatureOf (f : Term n) := pair (Links.shape f) (Denials.rank f)

def pairShape (f h : Term n) :
    Proof Δ (.eq (tl (Links.shape (joinF f h))) (pair (signatureOf f) (signatureOf h))) := by
  let ys := Links.params (joinF f h)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (joinF f h)) := .equation (.proj 0 ys)
  have tag := (firstEq e).eqTrans (headEq _ _)
  have no := Orient.equalNo tag (numeralEquation ys 8) (Anchor.distinct 9 8 (by decide))
  have yes := Orient.equalYes tag (numeralEquation ys 9)
  have data := (moreEq e).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have l := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys)) A).eqTrans
    (leftRead shapeStep _ _ _)
  have r := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys)) B).eqTrans
    (rightRead shapeStep _ _ _)
  have L := binaryComp .pairCode _ _ ys l (unaryComp gradeCode _ ys A)
  have R := binaryComp .pairCode _ _ ys r (unaryComp gradeCode _ ys B)
  exact (mapOne .rightCode (mapOne .pred (openShape _))).eqTrans ((tailEq _ _).eqTrans
    (Orient.selectNo no (Orient.selectYes yes (binaryComp .pairCode _ _ ys L R))))

def unpackSignature (e : Proof Δ (.eq (signatureOf f) (signatureOf h))) :
    Proof Δ (compatible f h) :=
  .conjIntro ((pairFields.left _ _).symmEq.eqTrans
    ((mapOne .leftCode e).eqTrans (pairFields.left _ _)))
    ((pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode e).eqTrans (pairFields.right _ _)))

def ordered (same : Proof Δ (compatible (joinF f h) (joinF a b))) :
    Proof Δ (.conj (compatible f a) (compatible h b)) := by
  have e := (pairShape (Δ := Δ) f h).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred (Proof.conjLeft same))).eqTrans (pairShape a b))
  exact .conjIntro (unpackSignature ((pairFields.left _ _).symmEq.eqTrans
    ((mapOne .leftCode e).eqTrans (pairFields.left _ _))))
    (unpackSignature ((pairFields.right _ _).symmEq.eqTrans
      ((mapOne .rightCode e).eqTrans (pairFields.right _ _))))

def exposePair (e : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.eq f (joinF (fst (tl f)) (snd (tl f)))) := by
  have live : Proof Δ (nonzeroTerm f) := by
    refine .impIntro (.impElim (.succNotZero (.numeral 8)) ?_)
    exact (PRA.under _ e.symmEq).eqTrans ((mapOne .leftCode
      ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero)
  exact (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode e (PairRange.allPairs _).symmEq)
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
