import TimeTravelZF.CounterParameters
import TimeTravelZF.TupleReflection
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullGround
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Arithmetic.Stopping

def countStep : Program 2 :=
  let c : Program 2 := .proj 0
  ifZero.apply₃ c (.zero 2) (succ.apply₁ (readTable.apply₃ c (.proj 1) (headP.apply₁ c)))

def countNil : Proof Δ (.eq (.unary tupleLength .zero) .zero) := by
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases (.unary (table countStep) .zero) Fin.elim0)
  refine (Unary.courseEq countStep .zero).eqTrans ?_
  unfold countStep
  exact takeZero (.proj 0) (.zero 2) _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))

def countNode (x s : Term n) : Proof Δ (.eq (.unary tupleLength (push x s))
    (.unary .succ (.unary tupleLength s))) := by
  let c := push x s
  let xs : Fin 2 → Term n := Fin.cases c (Fin.cases (.unary (table countStep) c) Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) xs) c) := .equation (.proj 0 xs)
  have tail := (unaryComp headP _ xs h).eqTrans (pairFields.headNode x s)
  have r := (ternaryComp .readTable _ (.proj 1) _ xs h (.equation (.proj 1 xs)) tail).eqTrans
    (Unary.readBody countStep x s)
  refine (Unary.courseEq countStep c).eqTrans ?_
  unfold countStep
  exact takeSucc (.proj 0) (.zero 2) _ xs (h.eqTrans (nodeEq _ _)) (unaryComp .succ _ xs r)

def count : (xs : List (Term n)) →
    Proof Δ (.eq (.unary tupleLength (packedRev xs)) (.numeral xs.length))
  | [] => countNil
  | x :: xs => (countNode x _).eqTrans (mapOne .succ (count xs))

def matrixCode (k : Nat) (A : Signed.Formula) : Term n :=
  Rename.shapeTerm 0 Term.numeral (ZF.Omega.translate k A)

def translateBody (k : Nat) (A : Signed.Formula) :
    Proof Δ (.eq (.binary (ArithmeticTranslation.bodyAt valuePair) (.numeral k) (.numeral A.code))
      (matrixCode k A)) := by
  let B := ZF.Omega.translate k A
  have h := Ground.binary (Δ := Δ) (ArithmeticTranslation.bodyAt valuePair) k A.code
  rw [ArithmeticTranslation.eval_bodyAt valuePair eval_valuePair] at h
  have r := Ground.binary (Δ := Δ) (fixedZF 2 B) 0 0
  rw [eval_fixedZF] at r
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  exact h.eqTrans (r.symmEq.eqTrans (Clauses.fixedSyntax xs B))

def widthEq (A : Signed.Formula) :
    Proof Δ (.eq (.unary ArityProgram.formulaArity (.numeral A.code))
      (.unary .succ (.numeral A.arity))) := by
  have e : ArityProgram.formulaArity.eval (Fin.cases A.code Fin.elim0) = A.arity + 1 :=
    (ArityProgram.eval_formula _).trans (Signed.Arity.f_code A)
  have h := Ground.unary (Δ := Δ) ArityProgram.formulaArity A.code
  rw [e] at h
  exact h

/-- The arithmetic formula is fixed, the tuple entries stay free. The
two numerical guards are proved inside PRA before using the wrapper. -/
def targetEq (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length) :
    Proof Δ (.eq (.binary conclusionAt (.numeral A.code) (packedRev xs))
      (block omegaCode (bindRev (matrixCode xs.length A) xs))) := by
  let ts : Fin 2 → Term n := Fin.cases (.numeral A.code) (Fin.cases (packedRev xs) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ts) (.numeral A.code)) := .equation (.proj 0 ts)
  have p : Proof Δ (.eq (.app (.proj 1) ts) (packedRev xs)) := .equation (.proj 1 ts)
  have k := (unaryComp tupleLength _ ts p).eqTrans (count xs)
  have w := (unaryComp ArityProgram.formulaArity _ ts e).eqTrans (widthEq A)
  have m := (binaryComp (ArithmeticTranslation.bodyAt valuePair) _ _ ts k e).eqTrans
    (translateBody _ A)
  have out := (binaryComp wrapTuple _ _ ts p m).eqTrans (wrapped _ xs)
  have plus := Ground.binary (Δ := Δ) .add xs.length 2
  rw [eval_add] at plus
  have diff := Ground.binary (Δ := Δ) .sub (xs.length + 2) (A.arity + 1)
  rw [eval_sub, show xs.length + 2 - (A.arity + 1) = (xs.length - A.arity) + 1 by omega] at diff
  have cap := (binaryComp .add _ _ ts k (numeralEquation ts 2)).eqTrans plus
  have positive := (binaryComp .sub _ _ ts cap w).eqTrans diff
  exact takeSucc _ (.zero 2) _ ts w (takeSucc _ (.zero 2) _ ts positive out)

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
