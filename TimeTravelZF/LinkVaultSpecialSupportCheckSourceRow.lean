import TimeTravelZF.LinkVaultSpecialSupportCheckSourceRule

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
namespace Origin
variable {labels shelf zs : Term n}
def fields : Arguments 2 9 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let config : Program 2 := .proj 1
  let mid := R (R data)
  let endSite := R (R (R (L mid)))
  let entry := L (R mid)
  let body := R entry
  let lists := R body
  .cons (L config) (.cons (R config) (.cons (L (R data))
    (.cons (L endSite) (.cons (R endSite) (.cons (L body) (.cons (L lists)
    (.cons (R lists) (.cons (R (R mid)) .nil))))))))
def inspect : Program 2 := .comp (Test.code test) fields

def equation (N g k f j v pc l w u ctx xs a refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.binary inspect row (pair N g))
      (.app (Test.code test) (Vault.values N g f l w ctx xs a refs))) := by
  let row := Mixed.item k f j v pc l w u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases (pair N g) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have params : Proof Δ (.eq (.app (.proj 1) ys) (pair N g)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have lists := (unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code test) (xs := argumentTerms ys fields)
    (ys := Vault.values N g f l w ctx xs a refs) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys params).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys params).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys lists).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys lists).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))))

def encode (k j v pc u : Term n) (ok : Proof Δ (check N g f l w ctx xs a refs)) :
    Proof Δ (Entries.valid inspect (pair N g) (Mixed.item k f j v pc l w u ctx xs a refs)) := by
  rw [← substTest] at ok
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ basic).give ok)

def decode (ok : Proof Δ (Entries.valid inspect (pair N g)
    (Mixed.item k f j v pc l w u ctx xs a refs))) : Proof Δ (check N g f l w ctx xs a refs) := by
  rw [← substTest]
  exact (Test.correct _ basic).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
