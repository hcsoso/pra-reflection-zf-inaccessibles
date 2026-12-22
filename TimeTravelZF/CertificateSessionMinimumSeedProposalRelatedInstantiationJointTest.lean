import TimeTravelZF.TripAgreementPromoteInduction
import TimeTravelZF.TripAgreementFusionDepth
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationFacts

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open ObjectWalk Occurrence Inputs
set_option maxRecDepth 6500
set_option maxHeartbeats 800000
namespace Transport
variable (op : Program 3)

/-- p is the numerical allowance. The object allowances r, t, q decrease only at object binders.
The extra copy a of f lets the numerical allowance decrease independently. -/
def index (a p f r g t z q : Term n) := pair (pair a p) (Restore.key f r g t z q)
def conditions (a p f r g t z q k u : Term n) :=
  Formula.conj (.eq a f) (.conj (.eq (D op (snd k) z (Rename.depth k p)) g)
    (.conj (Internal.lower p f) (.conj (Internal.lower (fst k) p)
      (.conj (Internal.lower r f) (.conj (Internal.lower t g)
        (.conj (Internal.lower q z) (ObjectWalk.check f r g t u)))))))
def claim (a p f r g t z q k u : Term n) :=
  Formula.imp ((conditions op) a p f r g t z q k u) (ObjectWalk.check f r z q u)
def schema : Formula 10 :=
  (claim op) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
theorem free : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
def vals (a p f r g t z q k u : Term n) : Fin 10 → Term n :=
  Fin.cases a (Fin.cases p (Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases z (Fin.cases q (Fin.cases k (Fin.cases u (Fin.elim0))))))))))

open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
theorem inst (a p f r g t z q k u : Term n) :
    (schema op).subst (vals a p f r g t z q k u) = (claim op) a p f r g t z q k u := by
  simp only [schema,vals,claim,conditions,ObjectWalk.check,ObjectWalk.addr,pair,Rename.depth,D,Ternary.run,snd,Term.subst_ternary,
    fst,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 2 10 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L (i))) (.cons (R (L (i))) (.cons (L (L (R (i)))) (.cons (R (L (R (i)))) (.cons (L (L (R (R (i))))) (.cons (R (L (R (R (i))))) (.cons (L (R (R (R (i))))) (.cons (R (R (R (R (i))))) (.cons (L (e)) (.cons (R (e)) (.nil))))))))))
def test : Program 2 := .comp (Test.code (schema op)) fields
def below (k u i : Term n) := Inputs.passes (test op) i (pair k u)
def testEq (a p f r g t z q k u : Term n) :
    Proof Δ (.eq (.binary (test op) (index a p f r g t z q) (pair k u))
      (.app (Test.code (schema op)) (vals a p f r g t z q k u))) := by
  let ys : Fin 2 → Term n := Fin.cases (index a p f r g t z q) (Fin.cases (pair k u) Fin.elim0)
  have D : Proof Δ (.eq (.app (.proj 0) ys) (index a p f r g t z q)) := .equation (.proj 0 ys)
  have E : Proof Δ (.eq (.app (.proj 1) ys) (pair k u)) := .equation (.proj 1 ys)
  have A := (unaryComp .leftCode _ ys D).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys D).eqTrans (pairFields.right _ _)
  have C := (unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _)
  have F := (unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _)
  have G := (unaryComp .leftCode _ ys F).eqTrans (pairFields.left _ _)
  have H := (unaryComp .rightCode _ ys F).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ys fields)
    (ys := vals a p f r g t z q k u) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys A).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys A).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys C).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys C).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys G).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys G).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys H).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys H).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys E).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys E).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i))))))))))

def earlier (ih : Proof Δ ((below op) k u i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (index f p f r g t z q))))
    (ok : Proof Δ ((conditions op) f p f r g t z q k u)) : Proof Δ (ObjectWalk.check f r z q u) := by
  have e := (Test.correct _ (free op)).take
    (((testEq op) f p f r g t z q k u).symmEq.eqTrans (Inputs.read ih lt))
  rw [(inst op)] at e
  exact .impElim e ok

end Transport
end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
