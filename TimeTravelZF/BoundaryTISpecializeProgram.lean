import TimeTravelZF.BoundaryTISpecializeClose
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

open TreeScan.Travel.Agreement Arithmetic.Stopping
variable {k : Nat}

theorem arity (A : Signed.Formula) (ok : A.arity ≤ k) :
    A.arity ≤ (Reflection.variables k).length := by
  simpa only [Reflection.variables,List.length_ofFn] using ok

def program (A : Signed.Formula) (ok : A.arity ≤ k) : Program (k+1) :=
  Test.term (tree A (Reflection.variables k) (arity A ok) (.var 0))

theorem identity (t : Term n) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | app f args ih =>
    simp only [Term.subst]
    exact congrArg (Term.app f) (funext ih)

def execute (A : Signed.Formula) (ok : A.arity ≤ k) {Γ : List (Formula (k+1))} :
    Proof Γ (.eq (.app (program A ok) Term.var)
      (tree A (Reflection.variables k) (arity A ok) (.var 0))) := by
  have e := Test.termEq (Δ := Γ) Term.var (tree A (Reflection.variables k) (arity A ok) (.var 0))
  rw [identity] at e
  exact e

def law (q : Program 3) (A : Signed.Formula) (ok : A.arity ≤ k) : Formula (k+1) :=
  let xs := Reflection.variables k
  let g := Term.var (n := k+1) 0
  .imp (present g (rendered (Tuple.target A xs)))
    (.imp (present g (denial A xs))
      (Transfer.checked (Reader.scanner (table q A ok)) .zero (.app (program A ok) Term.var) g))

def reduceInPRA (q : Program 3) (A : Signed.Formula) (ok : A.arity ≤ k) :
    Proof (n := 0) [] (Formula.close (k+1) (law q A ok)) := by
  refine Proof.close (.impIntro (.impIntro ?_))
  have a := reduce (Δ := [present (.var 0) (denial A (Reflection.variables k)),
    present (.var 0) (rendered (Tuple.target A (Reflection.variables k)))]) q A (arity A ok)
    (g := .var 0) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  have b := Reader.change (execute A ok).symmEq (.refl .zero) a
  have h : table q A (arity A ok) = table q A ok := by
    have len : (Reflection.variables k).length = k := by simp [Reflection.variables]
    exact (show ∀ j, j = k → ∀ t : A.arity ≤ j, table q A t = table q A ok from
      by intro j hj; subst j; intro t; rfl) _ len _
  rw [h] at b
  exact b


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
