import TimeTravelZF.LinkVaultSpecialSupportCheck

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
def rep (w : Term n) := hd (Env.obj w)
def which (w : Term n) := hd (fst w)
def chosen (w : Term n) := Env.get (tl (Env.obj w)) (fst (tl (fst w)))

def demandAt (N g u w b : Term n) :=
  read N g u (rep w) (Exit.key w) b (chosen w)

def condition (N g u l w : Term n) :=
  Formula.imp (.eq l .zero)
    (.conj (.imp (.eq (which w) (.numeral 3)) (demandAt N g u w .zero))
    (.conj (.imp (.eq (which w) (.numeral 4)) (demandAt N g u w .zero))
      (.imp (.eq (which w) (.numeral 5)) (demandAt N g u w .one))))

def template : Formula 5 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem freeRow : QuantifierFree template := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 1200000 in
theorem substRow (N g u l w : Term n) :
    template.subst (Links.values N g u l w) = condition N g u l w := by
  simp only [template,Links.values,condition,demandAt,rep,which,chosen,hd,tl,Exit.key,Env.obj,
    read,atKey,paid,extra,priorDot,stored,inc,point,Grid.indices,Travel.dot,Travel.slot,Travel.width,Internal.lower,
    funds,pageBelow,mem,Env.get,size,fst,snd,pair,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 5 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let config : Program 2 := .proj 1
  let mid := R (R data)
  let endSite := R (R (R (L mid)))
  .cons (L config) (.cons (R config) (.cons (L (L (R mid)))
    (.cons (L endSite) (.cons (R endSite) .nil))))
def inspect : Program 2 := .comp (Test.code template) fields

def equation (N g k f j v pc l w u ctx xs a refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.binary inspect row (pair N g))
      (.app (Test.code template) (Links.values N g u l w))) := by
  let row := Mixed.item k f j v pc l w u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases (pair N g) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have params : Proof Δ (.eq (.app (.proj 1) ys) (pair N g)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys fields)
    (ys := Links.values N g u l w) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys params).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys params).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))

def encode (k f j v pc ctx xs a refs : Term n) (ok : Proof Δ (condition N g u l w)) :
    Proof Δ (Entries.valid inspect (pair N g) (Mixed.item k f j v pc l w u ctx xs a refs)) := by
  rw [← substRow] at ok
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give ok)

def decode (ok : Proof Δ (Entries.valid inspect (pair N g)
    (Mixed.item k f j v pc l w u ctx xs a refs))) : Proof Δ (condition N g u l w) := by
  rw [← substRow]
  exact (Test.correct _ freeRow).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
