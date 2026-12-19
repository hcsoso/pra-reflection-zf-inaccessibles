import TimeTravelZF.BoundaryTIReaderInduction
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Reader
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep stepPair successorBody)
open Aux.Rows (vacant represents)
variable {q : Program 3} {i d g r : Term n}

open Script.Counter
open Script.Counter.Evaluation.Conflict (recursor)
open ZF.Bisimulation

def renderZero : Proof Δ (.eq (rendered (Numerals.num .zero)) (value .zero)) :=
  (mapOne (Source.render templates) Numerals.zeroEq).eqTrans
    ((Theory.Compile.quote Encode.args (ZF.Omega.zero 0)).symmEq.eqTrans firstValue.symmEq)

def renderStep (h : Proof Δ (.eq (rendered (Numerals.num i)) (value i))) :
    Proof Δ (.eq (rendered (Numerals.num (.unary .succ i))) (value (.unary .succ i))) := by
  have e := mapOne (Source.render templates) (Numerals.nextEq (Δ := Δ) i)
  refine e.eqTrans ((renderExists _).eqTrans (Proof.eqTrans ?_ (nextValue i).symmEq))
  refine mapTwo .nodeCode (.refl _) ((renderJoin _ _).eqTrans ?_)
  exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode h
    (Theory.Compile.quote Encode.args (ZF.Omega.successor 0 1)).symmEq)

def render (i : Term n) : Proof Δ (.eq (rendered (Numerals.num i)) (value i)) := by
  let A := Formula.eq (rendered (Numerals.num (.var 0 : Term (n+1)))) (value (.var 0))
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,rendered,Numerals.num,value,recursor,
        Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact renderZero
    · simp only [A,atSuccessor,Formula.subst,rendered,Numerals.num,value,recursor,
        Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact .impIntro (renderStep (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,Formula.subst,rendered,Numerals.num,value,recursor,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
    using Proof.allElim i all

def useTree (i g : Term n) := unaryCell 1 (frame i) g (script i)

def useNumeral (q : Program 3) (bound : Proof Δ (Internal.lower d .one))
    (pos : Proof Δ (present g (rendered (Numerals.num i))))
    (bad : Proof Δ (present g (tagTerm 8 (rep i 0)))) :
    Proof Δ (Transfer.checked (scanner q) d (useTree i g) g) := by
  have old := build q i bound
  have ctx := Keep.cons bad (Keep.cons (m := 0) (u := .zero) (Literal.member (render i) pos) (.refl _))
  exact .conjIntro (Keep.intro (basePath (q := q) (.second (.second (.first .here))))
    ctx (.conjLeft old)) (WidthScan.keep (.conjRight old))

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
