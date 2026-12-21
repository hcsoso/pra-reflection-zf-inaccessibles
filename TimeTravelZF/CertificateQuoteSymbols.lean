import TimeTravelZF.CertificateRouteCopyTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


def code (j : Nat) (a b : Term n) := Fuel.binary j a b
def taggedAt (i : Nat) (a : Term n) :=
  code (program .nodeCode) (.numeral (program (Source.Quote.lit i))) a
def pairedAt (a b : Term n) := code (program .pairCode) a b

def codeEq {p q : P} (j : Nat)
    (l : Proof Δ (.eq (.app p (slots a b)) x)) (r : Proof Δ (.eq (.app q (slots a b)) y)) :
    Proof Δ (.eq (.app (binary j p q) (slots a b)) (code j x y)) :=
  wrapAt 3 (wrapAt 2 (wrapAt j (pairAt l (pairAt r (constantAt 0 _)))))

def tagEq {p : P} (i : Nat) (h : Proof Δ (.eq (.app p (slots a b)) x)) :
    Proof Δ (.eq (.app (tagged i p) (slots a b)) (taggedAt i x)) :=
  codeEq _ (constantAt _ _) h

def pairEq {p q : P}
    (l : Proof Δ (.eq (.app p (slots a b)) x)) (r : Proof Δ (.eq (.app q (slots a b)) y)) :
    Proof Δ (.eq (.app (paired p q) (slots a b)) (pairedAt x y)) :=
  codeEq _ l r

def ok (x : Term n) := symbolOk (.numeral 2) x
def tagOk (j : Nat) (h : Proof Δ (ok x)) : Proof Δ (ok (taggedAt j x)) :=
  JournalCode.twoOk (fixedSymbol .nodeCode) (fixedSymbol (Source.Quote.lit j)) h
def pairOk (h : Proof Δ (ok x)) (r : Proof Δ (ok y)) : Proof Δ (ok (pairedAt x y)) :=
  JournalCode.twoOk (fixedSymbol .pairCode) h r

def next (i : Term n) : Proof Δ (.eq (.unary literal (.unary .succ i))
    (Fuel.unary (program .succ) (.unary literal i))) := by
  let xs := slots i (.unary literal i)
  have h : Proof Δ (.eq (.app (.proj 1) xs) (.unary literal i)) := .equation (.proj 1 xs)
  exact (iterStep _ _ i).eqTrans
    (wrapAt 3 (wrapAt 1 (wrapAt (program .succ) (pairAt h (constantAt 0 xs)))))

def literalOk (i : Term n) : Proof Δ (symbolOk (.numeral 2) (.unary literal i)) := by
  let A := symbolOk (.numeral 2) (.unary literal (.var (n := n+1) 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,Term.subst_one,
        Term.subst_unary,Term.subst,Fin.cases_zero]
      exact (mapTwo Symbol.valid (iterBase (program (.zero 2)) Fuel.step) (.refl (.numeral 2))).eqTrans
        (fixedSymbol (.zero 2))
    · simp only [A,symbolOk,atSuccessor,Formula.subst,Term.subst_binary,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,Term.subst_one,
        Term.subst_unary,Term.subst,Fin.cases_zero]
      exact .impIntro ((mapTwo Symbol.valid (next _) (.refl (.numeral 2))).eqTrans
        (Parameter.composition (fixedSymbol .succ) (Fuel.consVector (.logical (.premise .zero)) (Fuel.nilVector (.numeral 2)))))
  simpa only [A,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,Term.subst_one,
    Term.subst_unary,Term.subst,Fin.cases_zero] using Proof.allElim i h


end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked