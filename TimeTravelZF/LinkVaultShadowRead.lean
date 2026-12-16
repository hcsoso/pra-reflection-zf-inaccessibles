import TimeTravelZF.LinkVaultShadow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
set_option maxHeartbeats 800000 in
def equation (f x t r a b q u v : Term n) :
    Proof Δ (.eq (value (node (Cert.header f x t r) a b) (node q u v))
      (.app (Test.code schema) (vals f x t r q u v (value a u) (value b v)))) := by
  let h := Cert.header f x t r
  let idx := pair (node h a b) (node q u v)
  let ys := input idx (.binary (paramTable step) idx .zero) .zero
  have data : Proof Δ (.eq (.app (.proj 0) ys) idx) := .equation (.proj 0 ys)
  have cert := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have tree := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have head := (firstEq cert).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have kids := (moreEq cert).eqTrans (tailEq _ _)
  have labels := (moreEq tree).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have U := (unaryComp .leftCode _ ys labels).eqTrans (pairFields.left _ _)
  have V := (unaryComp .rightCode _ ys labels).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys))
    (binaryComp .pairCode _ _ ys A U)).eqTrans
    (paramRead step .zero (Compare.smaller (leftSmaller h a b) (leftSmaller q u v)))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys))
    (binaryComp .pairCode _ _ ys B V)).eqTrans
    (paramRead step .zero (Compare.smaller (rightSmaller h a b) (rightSmaller q u v)))
  refine (courseEquation step idx .zero).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals f x t r q u v (value a u) (value b v)) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
    (consEq ((firstEq tree).eqTrans (headEq _ _))
    (consEq U (consEq V (consEq ca (consEq cb (fun j => Fin.elim0 j)))))))))

def read (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid q c z)) :
    Proof Δ (facts f x (note c) (pointer c) (lhs c) (rhs c) q (lhs z) (rhs z)) := by
  have h := (mapTwo (paramCourse step) (mapTwo .pairCode shape.symmEq
    (Proof.conjLeft ok).symmEq) (.refl .zero)).eqTrans (Proof.conjRight ok)
  unfold facts
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def stamp (q u v : Term n) : Proof Δ (stamped q (node q u v)) :=
  mapTwo .nodeCode (.refl _) ((tailEq _ _).symmEq.eqTrans (PairRange.allPairs _).symmEq)

def make (ok : Proof Δ (facts f x t r a b q u v)) :
    Proof Δ (valid q (node (Cert.header f x t r) a b) (node q u v)) := by
  unfold facts at ok
  rw [← inst] at ok
  exact .conjIntro (stamp _ _ _) ((equation _ _ _ _ _ _ _ _ _).eqTrans
    ((Test.correct _ free).give ok))

def change (eq : Proof Δ (.eq q e)) (ok : Proof Δ (valid q c z)) :
    Proof Δ (valid e c z) :=
  .conjIntro ((Proof.conjLeft ok).eqTrans (mapTwo .nodeCode eq (.refl _))) (.conjRight ok)
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
