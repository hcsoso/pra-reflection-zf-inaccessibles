import TimeTravelZF.LinkVaultClash
import TimeTravelZF.LinkRenameShape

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
def address (c h : Term n) := pair c h
def request (a u j : Term n) := pair a (pair u j)
def child (c h table b d : Term n) := Term.ternary .readTable (address c h) table (address b d)
def firstTarget (h : Term n) :=
  Term.ternary .ifZero (.binary .sub (.numeral 10) (hd h)) (tl h) (lhs h)

def targetPair (tag : Proof Δ (.eq (hd h) (.numeral 9))) :
    Proof Δ (.eq (firstTarget h) (lhs h)) := by
  have e := (mapTwo .sub (numeralSum 9 1).symmEq tag).eqTrans (cancelFirst _ _)
  exact (mapThree .ifZero e (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def targetBody (tag : Proof Δ (.eq (hd h) (.numeral 10))) :
    Proof Δ (.eq (firstTarget h) (tl h)) :=
  (mapThree .ifZero ((mapTwo .sub (.refl _) tag).eqTrans (diffSelf _)) (.refl _) (.refl _)).eqTrans
    (zeroBranch _ _)

def build (a u j c h table : Term n) :=
  node (header h (sent j (physical c)) (moved a u (note c)) (pointer c))
    (child c h table (lhs c) (firstTarget h)) (child c h table (rhs c) (rhs h))

def body : Term 6 := build (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def args (a u j c h table : Term n) : Fin 6 → Term n :=
  Fin.cases a (Fin.cases u (Fin.cases j (Fin.cases c (Fin.cases h (Fin.cases table Fin.elim0)))))

set_option maxHeartbeats 800000 in
theorem substBody (a u j c h table : Term n) :
    body.subst (args a u j c h table) = build a u j c h table := by
  simp only [body,args,build,firstTarget,Term.numeral,Term.subst_zero,node,header,sent,physical,moved,Annotation.encode,keyDot,markDot,
    origin,keyData,markData,Annotation.page,Annotation.pivot,counter,Annotation.left,Annotation.frame,
    Annotation.deps,plus,copy,width,size,cap,credit,note,pointer,details,child,address,lhs,rhs,
    fst,snd,hd,tl,pair,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 3 6 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let p : Program 3 := .proj 2
  let i : Program 3 := .proj 0
  .cons (L p) (.cons (L (R p)) (.cons (R (R p)) (.cons (L i) (.cons (R i) (.cons (.proj 1) .nil)))))

def step : Program 3 := .comp (Test.term body) fields
def tree (a u j c h : Term n) :=
  Term.binary (paramCourse step) (address c h) (request a u j)
def prior (a u j c h : Term n) :=
  Term.binary (paramTable step) (address c h) (request a u j)

def equation (a u j c h : Term n) :
    Proof Δ (.eq (tree a u j c h) (build a u j c h (prior a u j c h))) := by
  let ys := input (address c h) (prior a u j c h) (request a u j)
  have index : Proof Δ (.eq (.app (.proj 0) ys) (address c h)) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 2) ys) (request a u j)) := .equation (.proj 2 ys)
  have rest := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  refine (courseEquation step _ _).eqTrans ?_
  have out := Test.termEq (Δ := Δ) (args a u j c h (prior a u j c h)) body
  rw [substBody] at out
  refine Proof.eqTrans ?_ out
  refine Proof.replaceArgs (f := Test.term body) (xs := argumentTerms ys fields)
    (ys := args a u j c h (prior a u j c h)) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys index).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys index).eqTrans (pairFields.right _ _))
    (consEq (.equation (.proj 1 ys)) (fun i => Fin.elim0 i))))))
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
