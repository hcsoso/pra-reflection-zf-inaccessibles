import TimeTravelZF.BoundaryTISpecializeRoot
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
variable {m : Nat}

def seed (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) : Formula (m+1) :=
  let xs := Reflection.variables m
  Formula.conj (Transfer.checked (Reader.scanner (table (extra k) A ok)) .zero
      (.app (rootProgram k A ok) Term.var) (context k A xs))
    (Stored.valid (Stored.fact A) (initial xs))

def seedInPRA (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof (n := 0) [] (Formula.close (m+1)
      (.imp (Theory.premise k m A)
        (.imp (NumberTerms.formula (Reflection.variables m) A).neg (seed k A ok)))) := by
  refine Proof.close (.impIntro (.impIntro (.conjIntro ?_ ?_)))
  · exact rootAt k A ok (.logical (.premise (.succ .zero)))
  · exact Stored.add (Answers.start (arity A ok) (.logical (.premise .zero))) (Stored.empty _)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
