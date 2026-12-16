import TimeTravelZF.LinkVaultReopen

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Retype
/-- Change only the formulas. Unlike a return, lifting neither sends
the evidence nor updates the location of an annotation. -/
def rebuild (c h table : Term n) :=
  node (header h (physical c) (note c) (pointer c))
    (Transport.child c h table (lhs c) (Transport.firstTarget h))
    (Transport.child c h table (rhs c) (rhs h))

def template : Term 3 := rebuild (.var 0) (.var 1) (.var 2)
theorem substTemplate (c h table : Term n) :
    template.subst (input c h table) = rebuild c h table := by
  simp only [template,rebuild,input,Transport.firstTarget,Term.numeral,Term.subst_zero,node,header,physical,
    note,pointer,details,Transport.child,Transport.address,lhs,rhs,fst,snd,hd,tl,pair,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 3 3 :=
  .cons (leftCode.apply₁ (.proj 0)) (.cons (rightCode.apply₁ (.proj 0)) (.cons (.proj 1) .nil))
def step : Program 3 := .comp (Test.term template) fields
def tree (c h : Term n) := Term.binary (paramCourse step) (Transport.address c h) .zero
def prior (c h : Term n) := Term.binary (paramTable step) (Transport.address c h) .zero

def equation (c h : Term n) :
    Proof Δ (.eq (tree c h) (rebuild c h (prior c h))) := by
  let ys := input (Transport.address c h) (prior c h) .zero
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (Transport.address c h)) := .equation (.proj 0 ys)
  refine (courseEquation step _ _).eqTrans ?_
  have out := Test.termEq (Δ := Δ) (input c h (prior c h)) template
  rw [substTemplate] at out
  refine Proof.eqTrans ?_ out
  refine Proof.replaceArgs (f := Test.term template) (xs := argumentTerms ys fields)
    (ys := input c h (prior c h)) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
      (consEq (.equation (.proj 1 ys)) (fun i => Fin.elim0 i)))

def readChild (lt : Proof Δ (Internal.lower (Transport.address c h) (.unary .succ (Transport.address b f)))) :
    Proof Δ (.eq (Transport.child c h (prior c h) b f) (tree b f)) :=
  paramRead step .zero lt

def link (same : Proof Δ (compatible f h)) (old : Proof Δ (row Links.test (pair log k) f t r)) :
    Proof Δ (row Links.test (pair log k) h t r) := by
  let P := Formula.eq (hd h) (.numeral 8)
  refine Links.encode (.impIntro ?_)
  have tag : Proof (P :: Δ) P := assumeEq
  have eq := PRA.under P same
  have src := Proof.impElim (PRA.under P (Links.decode old)) ((Proof.conjLeft (weak eq)).eqTrans tag)
  have pe := peel eq tag
  have rev : Proof (P :: Δ) (compatible (tl h) (tl f)) :=
    .conjIntro (Proof.conjLeft pe).symmEq (Proof.conjRight pe).symmEq
  exact .conjIntro (.conjLeft src) (.conjIntro (.conjLeft (.conjRight src))
    (Links.join rev (.conjRight (.conjRight src))))
end Retype
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
