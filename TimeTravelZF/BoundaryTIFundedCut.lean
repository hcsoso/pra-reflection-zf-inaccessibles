import TimeTravelZF.BoundaryTIFundedBudget
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction.Permanent
open Deduction.Permanent.Merge.Reserve.History
open Generate Generate.Command Generate.Command.Launch
open Travel.Funding (depth demand required)
open NumericBridge (Tower.grade)
variable {n k m : Nat} {Δ : List (Formula n)} {A : Signed.Formula}
open SourceBudget (branch)
variable {x a g l r : Term n}

def splitCost (N x a l r : Term n) :=
  Formula.conj (Internal.lower N (required a)) (.conj (branch N x l) (branch N x r))

def divide (k : Nat) (driver : Program 3) (A : Signed.Formula)
    (e : Proof Δ (.eq x (cutCell a g l r))) :
    let h := input k A x
    Proof Δ (splitCost (header h).budget x a l r) := by
  have c := fund (Δ := Δ) k driver A x
  exact SourceBudget.cutBounds e (.conjRight (.conjLeft c))

def costs (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let xs := Reflection.variables m
  let p := Term.var (n := m+1) 0
  let x := Term.app (Specialize.rootProgram k A ok) Term.var
  let a := rendered (Tuple.target A xs)
  let g := Specialize.context k A xs
  let left := Specialize.tree A xs (Specialize.arity A ok) (push a g)
  let right := Specialize.oldTree k p (Tuple.target A xs) (deniedCtx a g)
  let N := (header (input k A x)).budget
  Formula.conj (splitCost N x a left right)
    (branch N right (.binary (Denial.compile k) p (Tuple.target A xs)))

def costsInPRA (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof [] (Formula.close (m+1) (costs k A ok)) := by
  refine Proof.close ?_
  have e := Inputs.Test.termEq (Δ := []) Term.var
    (Specialize.combined k A (Reflection.variables m) (Specialize.arity A ok) (.var 0))
  rw [Specialize.identity] at e
  unfold Specialize.combined at e
  have split := divide k (.zero 3) A e
  exact .conjIntro split (SourceBudget.unaryBounds (.refl _)
    (.conjRight (.conjRight (.conjRight split))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
