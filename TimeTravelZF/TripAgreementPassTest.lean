import TimeTravelZF.TripAgreementPassPath

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Pass
variable {opening : Bool}
def keyAt (f r g t h p z q : Term n) := pair (addr f r g t) (addr h p z q)
def env (u v a b : Term n) := pair (pair u v) (pair a b)

def premise (opening : Bool) (f r g t p q u v a b : Term n) :=
  Formula.conj (Internal.lower r f) (.conj (Internal.lower (fst u) r)
    (.conj (Internal.lower t g) (.conj (Internal.lower p f)
    (.conj (Internal.lower (fst v) p) (.conj (Internal.lower q g)
    (.conj (change opening u v a b)
    (.conj (.eq (Rename.depth u r) (level opening (Rename.depth v p)))
      (ObjectWalk.check f r g t u))))))))

def claim (opening : Bool) (f r g t h p z q u v a b : Term n) :=
  Formula.imp (.eq f h) (.imp (.eq g z)
    (.imp (premise opening f r g t p q u v a b) (ObjectWalk.check f p g q v)))

def schema (opening : Bool) : Formula 12 :=
  claim opening (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)

set_option maxHeartbeats 1000000 in
theorem free (opening : Bool) : QuantifierFree (schema opening) := by
  cases opening <;> repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def vals (f r g t h p z q u v a b : Term n) : Fin 12 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases h (Fin.cases p (Fin.cases z (Fin.cases q (Fin.cases u (Fin.cases v (Fin.cases a (Fin.cases b (Fin.elim0))))))))))))

set_option maxHeartbeats 1500000 in
theorem inst (opening : Bool) (f r g t h p z q u v a b : Term n) :
    (schema opening).subst (vals f r g t h p z q u v a b) = claim opening f r g t h p z q u v a b := by
  cases opening <;> simp only [schema,claim,vals,premise,change,extend,level,board,saved,caller,
    Bool.false_eq_true,ite_true,ite_false,Rename.depth,ObjectWalk.check,addr,agrees,validAt,
    count,dots,size,same,graph,fst,snd,pair,push,Internal.lower,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero] <;> rfl

def fields : Arguments 2 12 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i : Program 2 := .proj 0
  let e : Program 2 := .proj 1
  .cons (L (L (L i))) (.cons (R (L (L i))) (.cons (L (R (L i))) (
    .cons (R (R (L i))) (.cons (L (L (R i))) (.cons (R (L (R i))) (
    .cons (L (R (R i))) (.cons (R (R (R i))) (.cons (L (L e)) (
    .cons (R (L e)) (.cons (L (R e)) (.cons (R (R e)) (
    .nil))))))))))))

def test (opening : Bool) : Program 2 := .comp (Test.code (schema opening)) fields
def below (opening : Bool) (u v a b i : Term n) := Inputs.passes (test opening) i (env u v a b)

def testEq (opening : Bool) (f r g t h p z q u v a b : Term n) :
    Proof Δ (.eq (.binary (test opening) (keyAt f r g t h p z q) (env u v a b))
      (.app (Test.code (schema opening)) (vals f r g t h p z q u v a b))) := by
  let ys : Fin 2 → Term n := Fin.cases (keyAt f r g t h p z q) (Fin.cases (env u v a b) Fin.elim0)
  have D : Proof Δ (.eq (.app (.proj 0) ys) (keyAt f r g t h p z q)) := .equation (.proj 0 ys)
  have E : Proof Δ (.eq (.app (.proj 1) ys) (env u v a b)) := .equation (.proj 1 ys)
  have DL := (unaryComp .leftCode _ ys D).eqTrans (pairFields.left _ _)
  have DLL := (unaryComp .leftCode _ ys DL).eqTrans (pairFields.left _ _)
  have DLLL := (unaryComp .leftCode _ ys DLL).eqTrans (pairFields.left _ _)
  have DLLR := (unaryComp .rightCode _ ys DLL).eqTrans (pairFields.right _ _)
  have DLR := (unaryComp .rightCode _ ys DL).eqTrans (pairFields.right _ _)
  have DLRL := (unaryComp .leftCode _ ys DLR).eqTrans (pairFields.left _ _)
  have DLRR := (unaryComp .rightCode _ ys DLR).eqTrans (pairFields.right _ _)
  have DR := (unaryComp .rightCode _ ys D).eqTrans (pairFields.right _ _)
  have DRL := (unaryComp .leftCode _ ys DR).eqTrans (pairFields.left _ _)
  have DRLL := (unaryComp .leftCode _ ys DRL).eqTrans (pairFields.left _ _)
  have DRLR := (unaryComp .rightCode _ ys DRL).eqTrans (pairFields.right _ _)
  have DRR := (unaryComp .rightCode _ ys DR).eqTrans (pairFields.right _ _)
  have DRRL := (unaryComp .leftCode _ ys DRR).eqTrans (pairFields.left _ _)
  have DRRR := (unaryComp .rightCode _ ys DRR).eqTrans (pairFields.right _ _)
  have EL := (unaryComp .leftCode _ ys E).eqTrans (pairFields.left _ _)
  have ELL := (unaryComp .leftCode _ ys EL).eqTrans (pairFields.left _ _)
  have ELR := (unaryComp .rightCode _ ys EL).eqTrans (pairFields.right _ _)
  have ER := (unaryComp .rightCode _ ys E).eqTrans (pairFields.right _ _)
  have ERL := (unaryComp .leftCode _ ys ER).eqTrans (pairFields.left _ _)
  have ERR := (unaryComp .rightCode _ ys ER).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema opening)) (xs := argumentTerms ys fields)
    (ys := vals f r g t h p z q u v a b) (.equation (.comp _ fields ys)) ?_
  exact Annotation.consEq DLLL (Annotation.consEq DLLR (
    Annotation.consEq DLRL (Annotation.consEq DLRR (
    Annotation.consEq DRLL (Annotation.consEq DRLR (
    Annotation.consEq DRRL (Annotation.consEq DRRR (
    Annotation.consEq ELL (Annotation.consEq ELR (
    Annotation.consEq ERL (Annotation.consEq ERR (
    fun i => Fin.elim0 i))))))))))))

def earlier (ih : Proof Δ (below opening u v a b i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (keyAt f r g t f p g q))))
    (ok : Proof Δ (premise opening f r g t p q u v a b)) :
    Proof Δ (ObjectWalk.check f p g q v) := by
  have e := (Test.correct _ (free opening)).take
    ((testEq opening f r g t f p g q u v a b).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim (.impElim (.impElim e (.refl _)) (.refl _)) ok
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
