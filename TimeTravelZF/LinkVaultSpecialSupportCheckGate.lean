import TimeTravelZF.LinkVaultSpecialSupportCheckScope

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
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Scope

def gate : Program 1 :=
  let R := fun x : Program 1 => rightCode.apply₁ x
  let id := leftCode.apply₁ (R (R (.proj 0)))
  (Test.code test).apply₁ (R (R (R (R id))))

def equation (k f j v pc l w u ctx xs a refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.unary gate row) (.unary (Test.code test) w)) := by
  let row := Mixed.item k f j v pc l w u ctx xs a refs
  let ys : Fin 1 → Term n := Fin.cases row Fin.elim0
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  have fr := (unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _)
  exact unaryComp (Test.code test) _ ys fr

def admit (N s x log f : Term n) (ok : Proof Δ (shape w)) (nz : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (Mixed.guarded gate w (Mixed.entryAt N s x log f w)) := by
  rw [← substTest] at ok
  exact .conjIntro nz ((equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ basic).give ok))

def extract (ok : Proof Δ (Mixed.guarded gate (Annotation.frame t) (Links.target t r))) :
    Proof Δ (shape (Annotation.frame t)) := by
  rw [← substTest]
  exact (Test.correct _ basic).take ((equation (Links.number r) (sourceF r) (origin t)
    (Annotation.pivot t) (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
    (context r) (Annotation.deps t) (notes r) (children r)).symmEq.eqTrans (.conjRight ok))

def shapeAt {shelf : Term n} (old : ArchiveState Δ gate N p s book log vault shelf)
    (hit : Proof Δ (pointsTo log k f t r)) (addr : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (shape (Annotation.frame t)) :=
  extract (.impElim (.conjLeft (Mixed.fetch old.saved.checked hit)) addr)

def selection (ok : Proof Δ (shape w)) (tag : Proof Δ (.eq (which w) (.numeral 5))) :
    Proof Δ (Travel.slot (argsOf w) (fst (bodyOf w)) (chosen w)) := by
  have e := Proof.conjRight (Proof.conjRight (Proof.conjRight ok))
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight e))) tag
  exact Inputs.available (.conjLeft (.conjRight h))

end Scope
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
