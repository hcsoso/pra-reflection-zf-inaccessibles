import TimeTravelZF.LinkVaultSpecialSupportCheckSourceAdmit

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
namespace Weight
open ZF.Bisimulation
variable {op : Program 2}
def weight (f : Term n) := Denials.rank (.unary TriggerKeys.embedCode f)
def sameGrade (op : Program 2) (f r k : Term n) :=
  Formula.eq (weight f) (weight (Rename.entry op f r k))

def normalize (h : Proof Δ (fitsAt d f)) : Proof Δ (fitsAt (arity f) f) :=
  liveEq (scopeOpen (arity f) f _ (.refl _)).symmEq
    (scopedBy (needLive (toValue h)) (withinNext (withinSelf _)))

def claim (op : Program 2) (f r k : Term n) :=
  Formula.imp (Internal.lower r f) (.imp (fitsAt (arity f) f) (sameGrade op f r k))

def schema (op : Program 2) : Formula 3 := claim op (.var 0) (.var 1) (.var 2)
theorem free (op : Program 2) : QuantifierFree (schema op) := .imp (.eq _ _) ( .imp (.imp (.eq _ _) .falsum) (.eq _ _))
theorem substClaim (op : Program 2) (f r k : Term n) :
    (schema op).subst (input f r k) = claim op f r k := by
  simp only [schema,claim,Internal.lower,sameGrade,weight,Denials.rank,Rename.entry,fitsAt,nonzeroTerm,Formula.neg,arity,
    Rename.key,input,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def selectors : Arguments 2 3 :=
  .cons (leftCode.apply₁ (.proj 0)) (.cons (rightCode.apply₁ (.proj 0)) (.cons (.proj 1) .nil))
def test (op : Program 2) : Program 2 := .comp (Test.code (schema op)) selectors
def below (op : Program 2) (k i : Term n) := passes (test op) i k

def testEq (op : Program 2) (f r k : Term n) :
    Proof Δ (.eq (.binary (test op) (pair f r) k) (.app (Test.code (schema op)) (input f r k))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair f r) (Fin.cases k Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (pair f r)) := .equation (.proj 0 ys)
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ys selectors)
    (ys := input f r k) (.equation (.comp _ selectors ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
      (consEq (.equation (.proj 1 ys)) (fun j => Fin.elim0 j)))

def earlier (ih : Proof Δ (below op k i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (pair f r)))) (fit : Proof Δ (Internal.lower r f))
    (sc : Proof Δ (fitsAt d f)) : Proof Δ (sameGrade op f r k) := by
  have h := (Test.correct _ (free op)).take ((testEq op f r k).symmEq.eqTrans (Inputs.read ih lt))
  rw [substClaim] at h
  exact .impElim (.impElim h fit) (normalize sc)

def advance (ih : Proof Δ (below op k i)) (ok : Proof Δ (claim op (fst i) (snd i) k)) :
    Proof Δ (below op k (.unary .succ i)) := by
  rw [← substClaim] at ok
  have h := (testEq _ _ _ _).eqTrans ((Test.correct _ (free op)).give ok)
  exact (Inputs.yes ((mapTwo (test op) (PairRange.allPairs i).symmEq (.refl _)).eqTrans h)).eqTrans ih
end Weight
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
