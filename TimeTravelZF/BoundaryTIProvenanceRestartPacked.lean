import TimeTravelZF.BoundaryTIProvenanceRestartSegment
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
open Theory.Compile (asserted)
open Launch.SourceBudget (funds)
open Merge.Reserve.History (numberSubst)

namespace Packed

def program (_ : Model) (_ : Nat) : Program 1 := .leftCode

def tree (M : Model) (k : Nat) (p : Term n) := Term.unary (program M k) p

def price (M : Model) (k : Nat) (p : Term n) :=
  Ordinary.budget (depth (tree M k p)) (M.extra k (tree M k p))

def fuel (M : Model) (k : Nat) : Program 1 := Inputs.Test.term (price M k (.var 0))

def fuelEq (M : Model) (k : Nat) (p : Term n) :
    Proof Δ (.eq (.unary (fuel M k) p) (price M k p)) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Fin.cases p Fin.elim0) (price M k (.var 0))
  simp only [price,Model.extra,reserve,tree,Ordinary.budget,Ordinary.bump,Ordinary.twice,depth,demand,
    Placement.summary,fst,snd,required,asserted,ClosedUse.form,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst,Term.subst] at e
  exact e

def input (M : Model) (k : Nat) (p : Term n) :=
  Launch.root k (.unary (fuel M k) p) p

def room (M : Model) (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (.unary (fuel M k) p) (M.extra k (tree M k p))) :=
  replaceBound (fuelEq M k p).symmEq (.refl _) (Ordinary.grade _ _)

def start (M : Model) (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (.unary (fuel M k) p) (demand (tree M k p))) :=
  extendBound (room M k p) (extendBound (fitOfGap (.refl _)) (fitOfGap (.refl _)))

def tower (M : Model) (j : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (input M (j+1) p)).budget (.unary .succ (required (asserted j)))) := by
  have h := extendBound (room M (Δ := Δ) (j+1) p) (fitOfGap (addComm _ _))
  have e := readRoot (Δ := Δ) (j+1) (.unary (fuel M (j+1)) p) p
  exact replaceBound e.budget.symmEq (.refl _) (withinNext (withinNext (incBound h)))

def readTree (M : Model) (k : Nat) (p data : Term n) :
    Proof Δ (.eq (tree M k (pair p data)) (M.tree k p)) :=
  (pairFields.left p data).eqTrans (Proof.equation (.proj 0 (Fin.cases p Fin.elim0))).symmEq

def readFuel (M : Model) (k : Nat) (p data : Term n) :
    Proof Δ (.eq (.unary (fuel M k) (pair p data)) (.unary (M.fuel k) p)) := by
  have e := readTree (Δ := Δ) M k p data
  refine (fuelEq M k _).eqTrans (Proof.eqTrans ?_ (M.fuelEq k p).symmEq)
  unfold price Model.price Model.extra reserve Ordinary.budget Ordinary.bump Ordinary.twice
    depth demand Placement.summary fst snd
  repeat first | exact e | exact Proof.refl _ | apply mapOne | apply mapTwo

end Packed
end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
