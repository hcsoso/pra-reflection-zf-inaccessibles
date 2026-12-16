import TimeTravelZF.LinkCert

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def equation (s w f x t r a b : Term n) :
    Proof Δ (.eq (value s w (node (header f x t r) a b))
      (.app (Test.code schema) (vals s w f x t r a b (value s w a) (value s w b)))) := by
  let h := header f x t r
  let i := node h a b
  let base := pair s w
  let ys := input i (.binary (paramTable step) i base) base
  have data : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 2) ys) base) := .equation (.proj 2 ys)
  have head := (firstEq data).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have kids := (moreEq data).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) A).eqTrans
    (paramRead step base (leftSmaller h a b))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) B).eqTrans
    (paramRead step base (rightSmaller h a b))
  refine (courseEquation step i base).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals s w f x t r a b (value s w a) (value s w b)) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
    (consEq A (consEq B (consEq ca (consEq cb (fun j => Fin.elim0 j))))))))))

def read (ok : Proof Δ (valid s w f x c)) :
    Proof Δ (facts s w f x (note c) (pointer c) (lhs c) (rhs c)) := by
  have e := (mapTwo (paramCourse step) (Proof.conjLeft ok).symmEq (.refl (pair s w))).eqTrans
    (Proof.conjRight ok)
  unfold facts
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def rootEq (f x t r a b : Term n) :
    Proof Δ (matchesAt f x (node (header f x t r) a b)) := by
  let c := node (header f x t r) a b
  have e : Proof Δ (.eq (details c) (pair t r)) :=
    (mapOne .rightCode ((mapOne .rightCode (headEq _ _)).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.right _ _)
  have h := (mapTwo .pairCode (.refl f) (mapTwo .pairCode (.refl x)
    ((PairRange.allPairs (details c)).eqTrans e))).symmEq
  exact mapTwo .nodeCode h ((tailEq _ _).symmEq.eqTrans (PairRange.allPairs (tl c)).symmEq)

def make (ok : Proof Δ (facts s w f x t r a b)) :
    Proof Δ (valid s w f x (node (header f x t r) a b)) := by
  unfold facts at ok
  rw [← inst] at ok
  exact .conjIntro (rootEq _ _ _ _ _ _) ((equation _ _ _ _ _ _ _ _).eqTrans
    ((Test.correct _ free).give ok))
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
