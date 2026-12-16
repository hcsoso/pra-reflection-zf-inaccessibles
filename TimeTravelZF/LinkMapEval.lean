import TimeTravelZF.LinkMapTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Transport
variable {key other : Term n}
set_option maxHeartbeats 1000000 in
def testEq (N p s y z j a d u v key other l log k c h : Term n) :
    Proof Δ (.eq (.binary test (address c h) (data N p s y z j a d u v key other l log k))
      (.app (Test.code schema) (values N p s y z j a d u v key other l log k c h))) := by
  let ys : Fin 2 → Term n := Fin.cases (address c h) (Fin.cases (data N p s y z j a d u v key other l log k) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (address c h)) := .equation (.proj 0 ys)
  have q0 : Proof Δ (.eq (.app (.proj 1) ys) (data N p s y z j a d u v key other l log k)) := .equation (.proj 1 ys)
  have q1 := (unaryComp .rightCode _ ys q0).eqTrans (pairFields.right _ _)
  have q2 := (unaryComp .rightCode _ ys q1).eqTrans (pairFields.right _ _)
  have q3 := (unaryComp .rightCode _ ys q2).eqTrans (pairFields.right _ _)
  have q4 := (unaryComp .rightCode _ ys q3).eqTrans (pairFields.right _ _)
  have q5 := (unaryComp .rightCode _ ys q4).eqTrans (pairFields.right _ _)
  have q6 := (unaryComp .rightCode _ ys q5).eqTrans (pairFields.right _ _)
  have q7 := (unaryComp .rightCode _ ys q6).eqTrans (pairFields.right _ _)
  have q8 := (unaryComp .rightCode _ ys q7).eqTrans (pairFields.right _ _)
  have q9 := (unaryComp .rightCode _ ys q8).eqTrans (pairFields.right _ _)
  have q10 := (unaryComp .rightCode _ ys q9).eqTrans (pairFields.right _ _)
  have q11 := (unaryComp .rightCode _ ys q10).eqTrans (pairFields.right _ _)
  have q12 := (unaryComp .rightCode _ ys q11).eqTrans (pairFields.right _ _)
  have q13 := (unaryComp .rightCode _ ys q12).eqTrans (pairFields.right _ _)
  have q14 := (unaryComp .rightCode _ ys q13).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys selectors)
    (ys := values N p s y z j a d u v key other l log k c h) (.equation (.comp _ selectors ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys q0).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q1).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q2).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q4).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q5).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q6).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q7).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q8).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q9).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q10).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q11).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q12).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q13).eqTrans (pairFields.left _ _))
    (consEq q14
    (consEq ((unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i)))))))))))))))))

def advance (ih : Proof Δ (below N p s y z j a d u v key other l log k i))
    (stepOk : Proof Δ (claim N p s y z j a d u v key other l log k (fst i) (snd i))) :
    Proof Δ (below N p s y z j a d u v key other l log k (.unary .succ i)) := by
  rw [← instantiate] at stepOk
  have ok := (testEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give stepOk)
  exact (Inputs.yes ((mapTwo test (PairRange.allPairs i).symmEq (.refl _)).eqTrans ok)).eqTrans ih
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
