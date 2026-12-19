import TimeTravelZF.BoundaryTISpecializeReuse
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
open Theory (conclusionEnd)
open Theory.Compile.TowerReplay (reuse reuseEq)
open Arithmetic.Stopping
variable {q : Program 3} {xs : List (Term n)} {k : Nat} {p a t : Term n}

def context (k : Nat) (A : Signed.Formula) (xs : List (Term n)) :=
  push (denial A xs) (Denial.context k)

def combined (k : Nat) (A : Signed.Formula) (xs : List (Term n)) (ok : A.arity ≤ xs.length)
    (p : Term n) :=
  let a := Tuple.target A xs
  let g := context k A xs
  cutCell (rendered a) g (tree A xs ok (push (rendered a) g))
    (oldTree k p a (deniedCtx (rendered a) g))

def rootCheck (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ xs.length)
    (h : Proof Δ (.eq (.binary (Theory.check k) p (Tuple.target A xs)) .one)) :
    Proof Δ (Transfer.checked (Reader.scanner (table (extra k) A ok)) .zero
      (combined k A xs ok p) (context k A xs)) := by
  let q := table (extra k) A ok
  have fit := WidthScan.Compiler.render (Proof.conjLeft (conclusionEnd k _ _ h))
  have left := reduce (g := push (rendered (Tuple.target A xs)) (context k A xs))
    (Δ := Δ) (extra k) A ok (presentHead _ _) (presentTail _ (presentHead _ _))
  have right := weaken k (q := Reader.scanner q)
    (extraPath A ok (.second .here)) (extraPath A ok (.first .here))
    (Reader.basePath (.second (.second (.first .here)))) (denial A xs) (Denial.prepare k h)
  exact .conjIntro (TreeScan.cut (Reader.rules q).cut (.conjLeft left) (.conjLeft right))
    (WidthScan.cut fit (.conjRight left) (.conjRight right))

def rootProgram (k : Nat) (A : Signed.Formula) {m : Nat} (ok : A.arity ≤ m) : Program (m+1) :=
  Test.term (combined k A (Reflection.variables m) (arity A ok) (.var 0))

def rootLaw (k : Nat) (A : Signed.Formula) {m : Nat} (ok : A.arity ≤ m) : Formula (m+1) :=
  .imp (Theory.premise k m A)
    (Transfer.checked (Reader.scanner (table (extra k) A ok)) .zero
      (.app (rootProgram k A ok) Term.var) (context k A (Reflection.variables m)))

def rootAt (k : Nat) (A : Signed.Formula) {m : Nat} (ok : A.arity ≤ m)
    {Γ : List (Formula (m+1))} (prem : Proof Γ (Theory.premise k m A)) :
    Proof Γ (Transfer.checked (Reader.scanner (table (extra k) A ok)) .zero
      (.app (rootProgram k A ok) Term.var) (context k A (Reflection.variables m))) := by
  have a := rootCheck (Δ := Γ) k A (arity A ok)
    (p := .var 0) prem
  have e := Test.termEq (Δ := Γ) Term.var
    (combined k A (Reflection.variables m) (arity A ok) (.var 0))
  rw [identity] at e
  have b := Reader.change e.symmEq (.refl .zero) a
  have h : table (extra k) A (arity A ok) = table (extra k) A ok := by
    have len : (Reflection.variables m).length = m := by simp [Reflection.variables]
    exact (show ∀ j, j = m → ∀ t : A.arity ≤ j, table (extra k) A t = table (extra k) A ok from
      by intro j hj; subst j; intro t; rfl) _ len _
  rw [h] at b
  exact b


def rootInPRA (k : Nat) (A : Signed.Formula) {m : Nat} (ok : A.arity ≤ m) :
    Proof (n := 0) [] (Formula.close (m+1) (rootLaw k A ok)) := by
  exact Proof.close (.impIntro (rootAt k A ok (.logical (.premise .zero))))


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
