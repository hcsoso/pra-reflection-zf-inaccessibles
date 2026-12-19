import TimeTravelZF.BoundaryTISpecializeChain
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open TreeScan.Travel.Agreement
open Reader (scanner)
variable {xs : List (Term n)} {d : Term n}

def table (q : Program 3) (A : Signed.Formula) {k : Nat} (ok : A.arity ≤ k) :=
  eitherP (ClosedUse.rule (Matrix.book A ok).closed) (menu A k q k)

def startCtx (A : Signed.Formula) (k : Nat) (g : Term n) :=
  deniedCtx (val (form (Matrix.bad A k))) g

def finishTree (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length) (g : Term n) :=
  (Matrix.book A ok).insert g (chain A xs.length xs.reverse [] (startCtx A xs.length g))

def finishCheck (q : Program 3) (A : Signed.Formula) (ok : A.arity ≤ xs.length)
    (room : Proof Δ (Internal.lower d (.numeral (xs.length+1))))
    (pos : Proof Δ (present g (Assemble.goal A xs (denial A xs)))) :
    Proof Δ (Transfer.checked (scanner (table q A ok)) d (finishTree A xs ok g) g) := by
  have rules := Reader.rules (table q A ok)
  have paths (j : Nat) (lt : j < xs.length) :
      Includes (rule A xs.length j) (scanner (table q A ok)) :=
    Reader.basePath (.second (.second (.second (.second (path A xs.length q xs.length j lt)))))
  refine Book.cut (Matrix.book A ok)
    (Reader.basePath (.second (.second (.second (.first .here))))) rules.cut ?_
  refine chainCheck A xs ok rules paths room xs.reverse [] (by simp) (presentTail _ pos) ?_
  rw [List.length_reverse]
  exact Literal.member (tagEq 8 (formulaQuote 0 (Matrix.bad A xs.length))) (presentHead _ _)

def tree (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length) (g : Term n) :=
  let z := denial A xs
  let h := Tuple.result A xs g
  Tuple.compiled A xs g (Assemble.branch A xs z h
    (finishTree A xs ok (push (Assemble.goal A xs z) h)))

def reduce (q : Program 3) (A : Signed.Formula) (ok : A.arity ≤ xs.length)
    (pos : Proof Δ (present g (rendered (Tuple.target A xs))))
    (bad : Proof Δ (present g (denial A xs))) :
    Proof Δ (Transfer.checked (scanner (table q A ok)) .zero (tree A xs ok g) g) := by
  have e := stable (Δ := Δ) A xs
  have room := (Tuple.supply A xs bad e).room
  refine Assemble.reduce _ ok pos bad e (fits A xs ok (fitOfGap (zeroAdd _))) ?_
  exact finishCheck q A ok room (presentHead _ _)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
