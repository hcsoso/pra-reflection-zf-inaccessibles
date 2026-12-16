import TimeTravelZF.LinkLiftCode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Retype
def claim (N p s log k c h : Term n) :=
  Formula.imp (valid (world N p s) (pair log k) (formula c) (physical c) c)
    (.imp (compatible (formula c) h)
      (valid (world N p s) (pair log k) h (physical c) (tree c h)))

def schema : Formula 7 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (N p s log k c h : Term n) : Fin 7 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases k (Fin.cases c (Fin.cases h Fin.elim0))))))

theorem inst (N p s log k c h : Term n) :
    schema.subst (vals N p s log k c h) = claim N p s log k c h := by
  simp only [schema,vals,claim,valid,value,matchesAt,node,header,note,pointer,details,
    formula,physical,world,tree,Transport.address,compatible,Links.shape,Denials.rank,lhs,rhs,hd,tl,
    fst,snd,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    Term.subst,Fin.cases_zero]
  rfl

def selectors : Arguments 2 7 :=
  let L := fun q : Program 2 => leftCode.apply₁ q
  let R := fun q : Program 2 => rightCode.apply₁ q
  let e : Program 2 := .proj 1
  .cons (L e) (.cons (L (R e)) (.cons (L (R (R e))) (.cons (L (R (R (R e))))
    (.cons (R (R (R (R e)))) (.cons (L (.proj 0)) (.cons (R (.proj 0)) .nil))))))

def env (N p s log k : Term n) := pair N (pair p (pair s (pair log k)))
def test : Program 2 := .comp (Test.code schema) selectors
def below (N p s log k i : Term n) := passes test i (env N p s log k)

def testEq (N p s log k c h : Term n) :
    Proof Δ (.eq (.binary test (Transport.address c h) (env N p s log k))
      (.app (Test.code schema) (vals N p s log k c h))) := by
  let ys : Fin 2 → Term n := Fin.cases (Transport.address c h) (Fin.cases (env N p s log k) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (Transport.address c h)) := .equation (.proj 0 ys)
  have q0 : Proof Δ (.eq (.app (.proj 1) ys) (env N p s log k)) := .equation (.proj 1 ys)
  have q1 := (unaryComp .rightCode _ ys q0).eqTrans (pairFields.right _ _)
  have q2 := (unaryComp .rightCode _ ys q1).eqTrans (pairFields.right _ _)
  have q3 := (unaryComp .rightCode _ ys q2).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys selectors)
    (ys := vals N p s log k c h) (.equation (.comp _ selectors ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys q0).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q1).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q2).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys q3).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys q3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))

def earlier (ih : Proof Δ (below N p s log k i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (Transport.address c h))))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h)) :
    Proof Δ (valid (world N p s) (pair log k) h x (tree c h)) := by
  have ok := (Test.correct _ free).take ((testEq _ _ _ _ _ _ _).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at ok
  have labels := identify (Proof.conjLeft old)
  have F := Proof.conjLeft labels
  have X := Proof.conjRight labels
  exact relabel (.refl _) X (.impElim (.impElim ok (relabel F.symmEq X.symmEq old))
    (Links.join (formulaEq F) same))

def advance (ih : Proof Δ (below N p s log k i))
    (one : Proof Δ (claim N p s log k (fst i) (snd i))) :
    Proof Δ (below N p s log k (.unary .succ i)) := by
  rw [← inst] at one
  have ok := (testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test (PairRange.allPairs i).symmEq (.refl _)).eqTrans ok)).eqTrans ih
end Retype
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
