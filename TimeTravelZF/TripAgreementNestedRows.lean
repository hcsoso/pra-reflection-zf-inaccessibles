import TimeTravelZF.TripAgreementTriplePagesBinders

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk.Nested
open Occurrence Inputs

open Agreement.Rows (positions selectors)

/-- Only a saved slot needs a history index. A later witness on the
receiving side is the shifted copy of its live coordinate. -/
def saved (s u a v i x m : Term n) :=
  Formula.conj (Travel.slot (history v) i x) (.conj (Travel.slot (history a) i m)
    (.conj (validAt (width u) x) (validAt (count s) m)))

def relation (s u a v i x m : Term n) :=
  Formula.imp (Formula.eq x (plus (width u) m)).neg (saved s u a v i x m)

def schema : Formula 7 :=
  relation (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | exact .falsum

theorem subst (s u a v i x m : Term n) :
    schema.subst (Rows.values s u a v i x m) = relation s u a v i x m := by
  simp only [schema,Rows.values,relation,Formula.neg,saved,Travel.slot,validAt,Internal.lower,
    history,width,count,size,dots,plus,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst,Fin.cases_zero]
  rfl

def test : Program 2 := .comp (Test.code schema) selectors

def equation (s u a v i x y : Term n) :
    Proof Δ (.eq (.binary test (pair i (pair x y)) (positions s u a v))
      (.app (Test.code schema) (Rows.values s u a v i x y))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i (pair x y)) (Fin.cases (positions s u a v) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i (pair x y))) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (positions s u a v)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  have last := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys selectors)
    (ys := Rows.values s u a v i x y) (.equation (.comp _ selectors ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys last).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys last).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))
      (fun j => Fin.elim0 j)))))))

def encode (h : Proof Δ (relation s u a v i x y)) :
    Proof Δ (row test (positions s u a v) i x y) := by
  rw [← subst] at h
  exact (equation _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give h)

def decode (h : Proof Δ (row test (positions s u a v) i x y)) :
    Proof Δ (relation s u a v i x y) := by
  rw [← subst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _).symmEq.eqTrans h)


def rows (s u a v h x m : Term n) := aligned test (positions s u a v) h x m

theorem riseRows (s u a v h x m : Term n) :
    (rows s u a v h x m).weaken =
      rows (rise s) (rise u) (rise a) (rise v) (rise h) (rise x) (rise m) := by
  simp only [rows,Rows.positions,aligned,Inputs.passes,bad,bundle,size,pair,
    Formula.weaken,Formula.rename,rise,Term.rename_binary,Term.rename_unary,Term.rename_zero]

def savedAt (old : Proof Δ (Mixed.exactRows s u a v h x m))
    (lt : Proof Δ (inRange h i)) :
    Proof Δ (row test (positions s u a v) (Env.get h i) (Env.get x i) (Env.get m i)) := by
  have L := Rows.read (Proof.conjLeft old) lt
  have sel := Rows.selected (Proof.conjRight old) lt
  have rest := Proof.conjRight (Proof.conjRight L)
  exact encode (.impIntro (PRA.under _ (.conjIntro (.conjLeft L)
    (.conjIntro sel (.conjIntro (.conjLeft rest) (.conjLeft (.conjRight (.conjRight rest))))))))

def fromSaved (old : Proof Δ (Mixed.exactRows s u a v h x m)) :
    Proof Δ (rows s u a v h x m) := by
  have A := Proof.conjLeft old
  exact Inputs.build (.conjLeft A) (.conjLeft (.conjRight A))
    (.impIntro (savedAt (PRA.under _ old) assumeEq))

def prepend (t : Term n) (old : Proof Δ (rows s u a v h x m)) :
    Proof Δ (rows s u a v (push .zero h) (push (plus (width u) t) x) (push t m)) :=
  Inputs.extend old (encode (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl _)))))
end ObjectWalk.Nested

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
