import TimeTravelZF.CertificateRouteTravelLaw

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)



def numeralStep (i : Term n) :
    Proof Δ (.eq (.unary Target.numerals (.unary .succ i))
      (appCode .one (.numeral (program .succ)) (cons (.unary Target.numerals i) .zero))) := by
  let xs := slots i (.unary Target.numerals i)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (.unary Target.numerals i)) := .equation (.proj 1 xs)
  have e := wrapAt 1 (wrapAt 1 (wrapAt (program .succ) (pairAt p (constantAt 0 xs))))
  exact (iterStep _ _ i).eqTrans e

def stableBase (r : Action n) (d : Term n) :
    Proof Δ (.eq (r.term d (.unary Target.numerals .zero)) (.unary Target.numerals .zero)) := by
  have e : Proof Δ (.eq (.unary Target.numerals .zero) zeroCode) := iterBase _ _
  exact (Template.Root.congr r d e).eqTrans ((Template.Root.fixedZero r d).eqTrans e.symmEq)

def stableStep (r : Action n) (d i : Term n) :
    Proof Δ (.imp (.eq (r.term d (.unary Target.numerals i)) (.unary Target.numerals i))
      (.eq (r.term d (.unary Target.numerals (.unary .succ i))) (.unary Target.numerals (.unary .succ i)))) := by
  refine .impIntro ?_
  have e := numeralStep (Δ := Formula.eq (r.term d (.unary Target.numerals i))
    (.unary Target.numerals i) :: Δ) i
  refine (Template.Root.congr r d e).eqTrans (Proof.eqTrans ?_ e.symmEq)
  exact Template.Root.app r _ _ ((r.link _ _ _).eqTrans
    (mapTwo .nodeCode (.logical (.premise .zero)) (r.empty _)))

def upAction : Action n → Action (n+1)
  | .shift => .shift
  | .inst a => .inst (rise a)

set_option linter.unusedSimpArgs false in
def fixedNumeral (r : Action n) (d i : Term n) :
    Proof Δ (.eq (r.term d (.unary Target.numerals i)) (.unary Target.numerals i)) := by
  let x : Term (n+1) := .unary Target.numerals (.var 0)
  let A := Formula.eq ((upAction r).term (rise d) x) x
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · cases r <;> simp only [A,x,upAction,Action.term,Action.mode,Walk.left,Walk.value,
        Walk.ordinary,Walk.parameter,Formula.instantiate,Formula.subst,Term.subst_unary,
        Term.subst_binary,Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero]
      · exact stableBase .shift _
      · rename_i a
        exact stableBase (.inst a) _
    · cases r <;> simp only [A,x,upAction,Action.term,Action.mode,Walk.left,Walk.value,
        Walk.ordinary,Walk.parameter,atSuccessor,Formula.subst,Term.subst_unary,
        Term.subst_binary,Term.subst_ternary,stepRise,Term.subst,Fin.cases_zero]
      · exact stableStep .shift (rise d) (.var 0)
      · rename_i a
        exact stableStep (.inst (rise a)) (rise d) (.var 0)
  have e := Proof.allElim i h
  cases r <;> simp only [A,x,upAction,Action.term,Action.mode,Walk.left,Walk.value,
    Walk.ordinary,Walk.parameter,Formula.instantiate,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero] at e <;> exact e

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode