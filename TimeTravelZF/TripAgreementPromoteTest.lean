import TimeTravelZF.TripAgreementRestoreInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Promote
open Rename (act)
variable {op : Program 2}
-- At a lifted leaf the available comparison is at the input formula.
def bindings (op : Program 2) (k u v : Term n) :=
  Formula.conj (.eq (fst u) (fst (snd v)))
    (.conj (.eq (board u) (board (snd v)))
    (.conj (.eq (saved u) (saved (snd v)))
      (SlotMap.reads op (fst k) (fst v) (snd k) (caller u) (caller (snd v)))))
def conditions (op : Program 2) (f r g t z q k u v : Term n) :=
  Formula.conj (.eq (Rename.Target.entry op g t k) z)
    (.conj (Internal.lower r f) (.conj (Internal.lower (fst u) r)
    (.conj (Internal.lower t g) (.conj (Internal.lower (fst k) t)
    (.conj (Internal.lower q z) (.conj (.eq (plus (Rename.depth u r) (fst v)) (Rename.depth k t))
      (.conj (bindings op k u v) (ObjectWalk.check f r g t u))))))))
def claim (op : Program 2) (f r g t z q k u v : Term n) :=
  Formula.imp (conditions op f r g t z q k u v) (ObjectWalk.check f r z q (snd v))
def schema (op : Program 2) : Formula 9 :=
  claim op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
theorem free (op : Program 2) : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem inst (op : Program 2) (f r g t z q k u v : Term n) :
    (schema op).subst (Restore.vals f r g t z q k u v) = claim op f r g t z q k u v := by
  simp only [schema,Restore.vals,claim,conditions,ObjectWalk.check,addr,pair,Rename.Target.entry,Rename.key,Rename.depth,
    bindings,board,saved,caller,SlotMap.reads,SlotMap.args,Inputs.passes,Inputs.bad,
    plus,snd,Term.subst_zero,fst,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,Fin.cases_zero]
  rfl
def test (op : Program 2) : Program 2 := .comp (Test.code (schema op)) Restore.fields
def below (op : Program 2) (k u v i : Term n) := Inputs.passes (test op) i (Restore.env k u v)
def testEq (op : Program 2) (f r h s g t k u v : Term n) :
    Proof Δ (.eq (.binary (test op) (Restore.key f r h s g t) (Restore.env k u v))
      (.app (Test.code (schema op)) (Restore.vals f r h s g t k u v))) := by
  let ys : Fin 2 → Term n := Fin.cases (Restore.key f r h s g t) (Fin.cases (Restore.env k u v) Fin.elim0)
  have D : Proof Δ (.eq (.app (.proj 0) ys) (Restore.key f r h s g t)) := .equation (.proj 0 ys)
  have E : Proof Δ (.eq (.app (.proj 1) ys) (Restore.env k u v)) := .equation (.proj 1 ys)
  have A := (unaryComp .leftCode _ ys D).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys D).eqTrans (pairFields.right _ _)
  have C := (unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _)
  have F := (unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _)
  have G := (unaryComp .rightCode _ ys E).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ys Restore.fields)
    (ys := Restore.vals f r h s g t k u v) (.equation (.comp _ Restore.fields ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys A).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys A).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys C).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys C).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys F).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys F).eqTrans (pairFields.right _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys E).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .leftCode _ ys G).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys G).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i)))))))))

def earlier (ih : Proof Δ (below op k u v i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (Restore.key f r g t z q))))
    (ok : Proof Δ (conditions op f r g t z q k u v)) : Proof Δ (ObjectWalk.check f r z q (snd v)) := by
  have e := (Test.correct _ (free op)).take
    ((testEq op f r g t z q k u v).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim e ok
end Promote
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
