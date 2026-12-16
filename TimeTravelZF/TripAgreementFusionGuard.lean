import TimeTravelZF.TripAgreementFusionLogic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Form
open Inputs.Archive.Links.Cert.Vault
variable {mode : Bool}

def guard (f r u : Term n) := Formula.conj (Internal.lower r f) (Internal.lower (fst u) r)
def rule (f r u x : Term n) := Formula.imp (guard f r u) (goal f (Rename.depth u r) (snd u) x)
def schema : Formula 4 := rule (.var 0) (.var 1) (.var 2) (.var 3)
theorem plain : QuantifierFree schema := .imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)
def vals (f r u x : Term n) : Fin 4 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases u (Fin.cases x Fin.elim0)))
theorem inst (f r u x : Term n) : schema.subst (vals f r u x) = rule f r u x := by
  simp only [schema,rule,guard,goal,run,frame,Walk.entry,Internal.lower,Rename.depth,Rename.key,
    fst,snd,pair,plus,push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst]
  rfl

def fields : Arguments 2 4 :=
  .cons (leftCode.apply₁ (.proj 0)) (.cons (rightCode.apply₁ (.proj 0))
    (.cons (leftCode.apply₁ (.proj 1)) (.cons (rightCode.apply₁ (.proj 1)) .nil)))
def test : Program 2 := .comp (Test.code schema) fields
def below (u x i : Term n) := Inputs.passes test i (pair u x)

def testEq (f r u x : Term n) :
    Proof Δ (.eq (.binary test (pair f r) (pair u x)) (.app (Test.code schema) (vals f r u x))) := by
  let ts : Fin 2 → Term n := Fin.cases (pair f r) (Fin.cases (pair u x) Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f r)) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (pair u x)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := vals f r u x) (.equation (.comp _ fields ts)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ts a).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ts a).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ts b).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ts b).eqTrans (pairFields.right _ _))
      (fun j => Fin.elim0 j))))

def earlier (ih : Proof Δ (below u x i)) (lt : Proof Δ (Internal.lower i (.unary .succ (pair f r))))
    (ok : Rename.Room Δ f r u) : Proof Δ (goal f (Rename.depth u r) (snd u) x) := by
  have e := (Test.correct _ plain).take ((testEq f r u x).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim e (.conjIntro ok.fits ok.cap)

structure Ready (Δ : List (Formula n)) (f r u x : Term n) where
  ih : Proof Δ (below u x (pair f r))
  space : Rename.Room Δ f r u

variable (h : Ready Δ f r u x)
include h

def Ready.under (A : Formula n) : Ready (A :: Δ) f r u x :=
  ⟨PRA.under A h.ih,⟨PRA.under A h.space.fits,PRA.under A h.space.cap⟩⟩

def Ready.recode (e : Proof Δ (.eq f g)) : Ready Δ g r u x :=
  ⟨(mapTwo (Inputs.check test) (mapTwo .pairCode e.symmEq (.refl _)) (.refl _)).eqTrans h.ih,
    h.space.change e⟩

def Ready.child (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (goal a (Rename.depth u r) (snd u) x) :=
  earlier h.ih (sameLevel h.space.fits lt) (h.space.below lt)

def Ready.binder (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (goal a (.unary .succ (Rename.depth u r)) (snd u) x) :=
  changeDepth (h.space.deeper lt)
    (earlier h.ih (TreeScan.underBinder h.space.fits lt) (h.space.bind lt))
end Form
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
