import TimeTravelZF.BoundaryTIVolumeRoot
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
def reserve (A : Signed.Formula) (t : Term n) :=
  Term.binary .add (demand t) (.numeral (NumericBridge.Tower.grade A+2))

def fuel (A : Signed.Formula) (t : Term n) := Ordinary.budget (depth t) (reserve A t)
def input (k : Nat) (A : Signed.Formula) (t : Term n) := Launch.root k (fuel A t) t

def credit (A : Signed.Formula) (N b t : Term n) :=
  Formula.conj (SourceBudget.funds N b t) (Internal.lower N (.numeral (NumericBridge.Tower.grade A+2)))

def fund (k : Nat) (driver : Program 3) (A : Signed.Formula) (t : Term n) :
    let g := input k A t
    Proof Δ (credit A (header g).budget (here k driver g .zero).board t) := by
  have f := readRoot (Δ := Δ) k (fuel A t) t
  have r := Ordinary.grade (Δ := Δ) (depth t) (reserve A t)
  have h := replaceBound f.budget.symmEq (.refl _) (withinNext (withinNext (withinNext r)))
  exact .conjIntro (.conjIntro (Launch.funded k driver _ _ t)
      (extendBound h (fitOfGap (.refl _))))
    (extendBound h (fitOfGap (addComm _ _)))

def budget (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  Launch.amount (fuel A (.app (Specialize.rootProgram k A ok) Term.var))

def launched (k : Nat) (driver : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let t := Term.app (Specialize.rootProgram k A ok) Term.var
  let g := input k A t
  Formula.conj (Volume.checkedSeed k A ok)
    (.conj (credit A (header g).budget (here k driver g .zero).board t)
      (.conj (current k (Generate.Command.compile k driver) g .zero) (Identity.atRow k (Generate.Command.compile k driver) g .zero)))

def start (k : Nat) (driver : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m)
    {Γ : List (Formula (m+1))} (seed : Proof Γ (Volume.checkedSeed k A ok)) :
    Proof Γ (launched k driver A ok) :=
  .conjIntro seed (.conjIntro (fund k driver A _) (Launch.begin _ _ _ _))

def startInPRA (k : Nat) (driver : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m A) (.imp (NumberTerms.formula (Reflection.variables m) A).neg
        (launched k driver A ok)))) :=
  Proof.close (.impIntro (.impIntro (start k driver A ok
    (Volume.startAt k A ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
