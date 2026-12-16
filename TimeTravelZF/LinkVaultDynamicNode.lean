import TimeTravelZF.LinkVaultDynamicCompare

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
def nodeEq (h : Ready Δ src (node k a b) r t u v) :
    Proof Δ (agreesAt src (node k a b) r t u v) := by
  let f := node k a b
  let y := Walk.inputs src f r u
  let z := Walk.inputs src f t v
  have e := Walk.original (Δ := Δ) src f r u
  have d := Walk.original (Δ := Δ) src f t v
  have tag := (firstEq e).eqTrans (firstEq d).symmEq
  have A := (moreEq e).eqTrans (tailEq _ _)
  have B := (moreEq d).eqTrans (tailEq _ _)
  have al := (unaryComp .leftCode _ y A).eqTrans (pairFields.left _ _)
  have bl := (unaryComp .leftCode _ z B).eqTrans (pairFields.left _ _)
  have ar := (unaryComp .rightCode _ y A).eqTrans (pairFields.right _ _)
  have br := (unaryComp .rightCode _ z B).eqTrans (pairFields.right _ _)
  have left := sameChild h al bl (leftSmaller _ _ _)
  have right := sameChild h ar br (rightSmaller _ _ _)
  have body := sameChild h A B (bodySmaller _ _)
  have inner := deepChild h A B (bodySmaller _ _)
  have args := (Walk.argument src f r u).eqTrans
    ((mapTwo .pairCode h.depth h.param).eqTrans (Walk.argument src f t v).symmEq)
  have row : Across Δ y z (Walk.row src) := by
    cases src
    · exact A.eqTrans B.symmEq
    · exact al.eqTrans bl.symmEq
  have terms := two .pairCode (two (Walk.op src) (al.eqTrans bl.symmEq) args)
    (two (Walk.op src) (ar.eqTrans br.symmEq) args)
  have zero : Across Δ y z (.zero 3) :=
    (Proof.equation (.zero y)).eqTrans (Proof.equation (.zero z)).symmEq
  have out : Across Δ y z (Walk.step src) :=
    two .nodeCode tag (choice 5 tag zero (choice 6 tag (two (Walk.op src) row args)
      (choice 8 tag terms (choice 9 tag body (choice 10 tag (two .pairCode left right)
        (choice 11 tag body inner))))))
  exact (courseEquation (Walk.step src) _ _).eqTrans
    (out.eqTrans (courseEquation (Walk.step src) _ _).symmEq)

def agree (h : Ready Δ src f r t u v) : Proof Δ (agreesAt src f r t u v) := by
  refine casesOf (P := .eq f .zero) (Q := nonzeroTerm f) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · exact redirect assumeEq ((emptyEq src r u).eqTrans (emptyEq src t v).symmEq)
  · have live : Proof (nonzeroTerm f :: Δ) (nonzeroTerm f) := branchAssumption _
    have e := (PairRange.nonempty live).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact redirect e (nodeEq ((h.weaken _).recode e))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
