import TimeTravelZF.BoundaryTISpecializeQuote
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

open Aux.ArithTransfer (numeric object fixNumeric)
open Aux.Rows (leastInductive represents)
open TreeScan.Travel.Agreement
variable {xs : List (Term n)} {k : Nat}

def denial (A : Signed.Formula) (xs : List (Term n)) :=
  tagTerm 8 (formula xs 0 (numeric Signed.Term.var A))

def stable (A : Signed.Formula) (xs : List (Term n)) :
    Proof Δ (.eq (.unary Commute.targetLift (denial A xs)) (denial A xs)) := by
  have e := lift (Δ := Δ) xs (numeric Signed.Term.var A).neg
  rw [F.lift,F.rename,fixNumeric] at e
  exact e

def fits (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length) {d : Term n}
    (room : Proof Δ (Internal.lower d (.numeral 0))) :
    Proof Δ (ObjectWalk.DiagonalRead.accepts d (denial A xs)) :=
  width xs (numeric Signed.Term.var A).neg (Matrix.scope (n := 0) A ok).1 room

theorem pure (xs : List (Term n)) (A : ZF.Formula) :
    formula xs 0 (F.embed A) = formula [] 0 (F.embed A) := by
  induction A <;> simp only [F.embed,formula, *]

def unchanged (xs : List (Term n)) (A : ZF.Formula) :
    Proof Δ (.eq (val (form (F.embed A))) (formula xs 0 (F.embed A))) := by
  rw [pure]
  exact formulaQuote 0 _

def paired {a b c d : Term n} (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (joinCode 9 a c) (joinCode 9 b d)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .pairCode e f)

def rep (k : Nat) (bound : k < xs.length) :
    Proof Δ (.eq (Assemble.arg xs k) (formula xs 0 (represents (.var k) k))) := by
  have e : Proof Δ (.eq (val (form (sameAt (k+1) 0))) (formula xs 0 (sameAt (k+1) 0))) := by
    unfold sameAt
    exact unchanged xs _
  have slotEq : term xs 0 (.var k) = numeral (xs[k]?.getD .zero) := by
    simp [term,plug,argument,List.getElem?_eq_getElem bound]
  rw [represents,formula,formula,formula,slotEq]
  exact mapTwo .nodeCode (.refl (.numeral 10)) (paired (.refl _) e)

def core (A : Signed.Formula) (xs : List (Term n)) :
    Proof Δ (.eq (Assemble.core A xs.length (denial A xs))
      (formula xs 0 (Matrix.payload A xs.length))) := by
  have e : Proof Δ (.eq (Assemble.least xs.length) (formula xs 0 (leastInductive xs.length))) := by
    unfold Assemble.least
    rw [← Rows.translateLeast]
    exact unchanged xs _
  exact paired e (paired (unchanged xs (ZF.Bisimulation.templates.translate
    (ZF.Omega.translate xs.length A))) (.refl _))

def rows (A : Signed.Formula) (xs : List (Term n)) (k : Nat) (bound : k ≤ xs.length) :
    Proof Δ (.eq (Assemble.all xs (Assemble.core A xs.length (denial A xs)) k)
      (formula xs 0 (Matrix.rows k (Matrix.payload A xs.length)))) := by
  match k with
  | 0 => exact core A xs
  | k+1 => exact paired (rep k bound) (rows A xs k (by omega))
termination_by structural k

def goal (A : Signed.Formula) (xs : List (Term n)) :
    Proof Δ (.eq (Assemble.goal A xs (denial A xs))
      (formula xs 0 (Matrix.rows xs.length (Matrix.payload A xs.length)))) :=
  rows A xs _ (Nat.le_refl _)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
