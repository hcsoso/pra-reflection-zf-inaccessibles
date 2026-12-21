import TimeTravelZF.CertificateSelectionRead
import TimeTravelZF.CertificatePathStable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


/-- x codes the numerical part of the frame and y codes the tuple.
The entries record equations of terms, so neither argument has to be a variable. -/
def lookup (i x : Term n) :=
  appCode (.numeral 2) (.numeral (program getDefault))
    (cons x (cons (.unary Target.numerals i) .zero))

def entry (i x y : Term n) := equals (lookup i x) (Path.component i y)
def prepend (i a x y : Term n) := Assembly.conj (entry i x y) a
def linkStep := TreeScan.Travel.Inputs.Test.term
  (prepend (.var (n := 4) 0) (.var 1) (.var 2) (.var 3))
def tableCode := Program.recNat (constNat 2 base) linkStep
def linksAt (x y i : Term n) := Term.ternary tableCode i x y

def empty (x y : Term n) : Proof Δ (.eq (linksAt x y .zero) (.numeral base)) :=
  (Proof.equation (.recZero (constNat 2 base) linkStep (slots x y))).eqTrans
    (constantAt base (slots x y))

theorem subPrepend {m : Nat} (σ : Fin n → Term m) :
    (prepend i a x y).subst σ =
      prepend (i.subst σ) (a.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [prepend,entry,lookup,Path.component,Path.drop,Path.unary,Assembly.conj,
    equals,appCode,cons,numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]

def unfoldLinks (i x y : Term n) :
    Proof Δ (.eq (linksAt x y (.unary .succ i))
      (Assembly.conj (entry i x y) (linksAt x y i))) := by
  let σ : Fin 4 → Term n := Fin.cases i (Fin.cases (linksAt x y i) (slots x y))
  have e := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ (prepend (.var 0) (.var 1) (.var 2) (.var 3))
  rw [subPrepend] at e
  exact (Proof.equation (.recSucc (constNat 2 base) linkStep (slots x y) i)).eqTrans e

def args (w x y : Term n) := Formula.conj (expression w x) (expression w y)
def entryOk (i : Term n) (h : Proof Δ (args w x y)) : Proof Δ (well w (entry i x y)) :=
  equalsOk (appTwo getDefault h.conjLeft (numeralOk _ _)) (Path.componentOk i h.conjRight)

def linksOk (i : Term n) (h : Proof Δ (args w x y)) : Proof Δ (well w (linksAt x y i)) := by
  let A := Formula.imp (args (rise w) (rise x) (rise y))
    (well (rise w) (linksAt (rise x) (rise y) (.var 0)))
  have e : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) ?_ ?_
    · simp only [A,args,expression,linksAt,well,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (Translation.moveWell (empty _ _) (baseOk _))
    · simp only [A,args,expression,linksAt,well,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (Translation.moveWell (unfoldLinks _ _ _)
        (andOk (entryOk _ (.logical (.premise .zero)))
          (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
  have r := Proof.allElim i e
  simp only [A,args,expression,linksAt,well,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] at r
  exact r.impElim h

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode