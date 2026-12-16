import TimeTravelZF.LinkCertList

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def formula (c : Term n) := fst (hd c)
def physical (c : Term n) := fst (snd (hd c))

def identify (m : Proof Δ (matchesAt f x c)) :
    Proof Δ (.conj (.eq (formula c) f) (.eq (physical c) x)) := by
  have e := (mapOne .leftCode (mapOne .pred m)).eqTrans (headEq _ _)
  exact .conjIntro ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
    ((mapOne .leftCode ((mapOne .rightCode e).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.left _ _))

def transfer (s t w z c : Term n) :=
  Formula.imp (valid s w (formula c) (physical c) c) (.eq (value t z c) .one)

def template : Formula 5 := transfer (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem simple : QuantifierFree template := .imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
theorem substTransfer (s t w z c : Term n) :
    template.subst (Links.values s t w z c) = transfer s t w z c := by
  simp only [template,Links.values,transfer,formula,physical,valid,value,matchesAt,node,header,note,pointer,
    details,lhs,rhs,fst,snd,hd,tl,pair,Formula.subst,Term.subst_one,Term.subst_binary,
    Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def args5 : Arguments 2 5 :=
  let base : Program 2 := .proj 1
  let rest := rightCode.apply₁ base
  let env := rightCode.apply₁ rest
  .cons (leftCode.apply₁ base) (.cons (leftCode.apply₁ rest)
    (.cons (leftCode.apply₁ env) (.cons (rightCode.apply₁ env) (.cons (.proj 0) .nil))))
def check5 : Program 2 := .comp (Test.code template) args5
def base (s t w z : Term n) := pair s (pair t (pair w z))
def below (s t w z i : Term n) := passes check5 i (base s t w z)

def testEq (s t w z c : Term n) :
    Proof Δ (.eq (.binary check5 c (base s t w z)) (.app (Test.code template) (Links.values s t w z c))) := by
  let ys : Fin 2 → Term n := Fin.cases c (Fin.cases (base s t w z) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 1) ys) (base s t w z)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys e).eqTrans (pairFields.right _ _)
  have env := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code template) (xs := argumentTerms ys args5)
    (ys := Links.values s t w z c) (.equation (.comp _ args5 ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys e).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _))
    (consEq (.equation (.proj 0 ys)) (fun j => Fin.elim0 j)))))

def earlier (ih : Proof Δ (below s t w z i)) (lt : Proof Δ (Internal.lower i (.unary .succ c)))
    (ok : Proof Δ (valid s w f x c)) : Proof Δ (valid t z f x c) := by
  have e := (Test.correct _ simple).take ((testEq s t w z c).symmEq.eqTrans (Inputs.read ih lt))
  rw [substTransfer] at e
  have labels := identify (Proof.conjLeft ok)
  exact .conjIntro (.conjLeft ok) (.impElim e
    (relabel (Proof.conjLeft labels).symmEq (Proof.conjRight labels).symmEq ok))

def advance (ih : Proof Δ (below s t w z i)) (one : Proof Δ (transfer s t w z i)) :
    Proof Δ (below s t w z (.unary .succ i)) := by
  rw [← substTransfer] at one
  exact (Inputs.yes ((testEq _ _ _ _ _).eqTrans ((Test.correct _ simple).give one))).eqTrans ih
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
