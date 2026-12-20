import TimeTravelZF.CertificateTupleBlocks

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)

theorem extendSub {r : Nat} (σ : Fin n → Term r) (i b g : Term n) :
    (Tuple.extendCtx i b g).subst σ =
      Tuple.extendCtx (i.subst σ) (b.subst σ) (g.subst σ) := by
  simp only [Tuple.extendCtx,Tuple.localCtx,Tuple.context,Tuple.actual,Script.Counter.Numerals.num,
    Literal.rep,Literal.numeral,val,rendered,imageOf,push,joinCode,tagTerm,Term.subst_binary,
    Term.subst_unary,Pattern.substNum,Term.subst_zero]

theorem openSub {r : Nat} (σ : Fin n → Term r) (i b g t : Term n) :
    (Tuple.openCell i b g t).subst σ =
      Tuple.openCell (i.subst σ) (b.subst σ) (g.subst σ) (t.subst σ) := by
  simp only [Tuple.openCell,unaryCell,Stock.cellTerm,imageOf,push,joinCode,tagTerm,Term.subst_binary,
    Term.subst_unary,Pattern.substNum,Term.subst_zero,Term.subst_one]

theorem bindSub {r : Nat} (σ : Fin n → Term r) (i b g t : Term n) :
    (Tuple.bind i b g t).subst σ =
      Tuple.bind (i.subst σ) (b.subst σ) (g.subst σ) (t.subst σ) := by
  simp only [Tuple.bind,openSub,Tuple.localCtx,Tuple.context,Tuple.actual,Script.Counter.Numerals.num,
    rendered,imageOf,push,joinCode,tagTerm,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Pattern.substNum]

def build (i b g : Term n) :=
  Pattern.expr (four i b g i) (Tuple.extendCtx (.var 0) (.var 1) (.var 2))

def combine (i b g t : Term n) :=
  Pattern.expr (four i b g t) (Tuple.bind (.var 0) (.var 1) (.var 2) (.var 3))

variable {r : Nat} {ρ : Fin n → Nat} {i b g t : Term n} {I B G R : Term r}

theorem buildEval (hi : eval ρ i = term I) (hb : eval ρ b = term B) (hg : eval ρ g = term G) :
    eval ρ (build i b g) = term (Tuple.extendCtx I B G) := by
  refine (Pattern.exprEval _ _ (four I B G I) ?_ (Tuple.extendCtx (.var 0) (.var 1) (.var 2))).trans ?_
  · intro j
    exact Fin.cases hi (Fin.cases hb (Fin.cases hg (Fin.cases hi (fun j => Fin.elim0 j)))) j
  · rw [extendSub]
    rfl

theorem combineEval (hi : eval ρ i = term I) (hb : eval ρ b = term B) (hg : eval ρ g = term G)
    (ht : eval ρ t = term R) :
    eval ρ (combine i b g t) = term (Tuple.bind I B G R) := by
  refine (Pattern.exprEval _ _ (four I B G R) ?_ (Tuple.bind (.var 0) (.var 1) (.var 2) (.var 3))).trans ?_
  · intro j
    exact Fin.cases hi (Fin.cases hb (Fin.cases hg (Fin.cases ht (fun j => Fin.elim0 j)))) j
  · rw [bindSub]
    rfl

def first (x : Term n) := Term.unary tailP x
def rest (x : Term n) := Term.unary headP x
theorem firstEval (ρ : Fin n → Nat) (x : Term n) :
    eval ρ (first x) = fstN (eval ρ x) := lhsValue (Test.term x) ρ
theorem restEval (ρ : Fin n → Nat) (x : Term n) :
    eval ρ (rest x) = sndN (eval ρ x) := rhsValue (Test.term x) ρ

end TimeTravelZF.Arithmetic.Certificate.TupleCode