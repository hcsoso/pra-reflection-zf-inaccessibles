import TimeTravelZF.BoundaryTIFundedProgress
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

structure Model where
  sentence : Signed.Formula
  catalogue : List Aux.F

def Model.program (_ : Model) (_ : Nat) : Program 1 := .proj 0

def Model.tree (M : Model) (k : Nat) (p : Term n) := Term.unary (M.program k) p

def Model.extra (M : Model) (k : Nat) (t : Term n) :=
  Term.binary .add (reserve M.sentence t) (required (asserted k.pred))

def Model.price (M : Model) (k : Nat) (p : Term n) :=
  Ordinary.budget (depth (M.tree k p)) (M.extra k (M.tree k p))

def Model.fuel (M : Model) (k : Nat) : Program 1 := Inputs.Test.term (M.price k (.var 0))

def Model.fuelEq (M : Model) (k : Nat) (p : Term n) :
    Proof Δ (.eq (.unary (M.fuel k) p) (M.price k p)) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Fin.cases p Fin.elim0) (M.price k (.var 0))
  simp only [price,extra,reserve,tree,Ordinary.budget,Ordinary.bump,Ordinary.twice,depth,demand,
    Placement.summary,fst,snd,required,asserted,ClosedUse.form,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst,Term.subst] at e
  exact e

def Model.input (M : Model) (k : Nat) (p : Term n) :=
  Launch.root k (.unary (M.fuel k) p) p

def Model.room (M : Model) (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (.unary (M.fuel k) p) (M.extra k (M.tree k p))) :=
  replaceBound (M.fuelEq k p).symmEq (.refl _) (Ordinary.grade _ _)

def Model.start (M : Model) (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (.unary (M.fuel k) p) (demand (M.tree k p))) :=
  extendBound (M.room k p) (extendBound (fitOfGap (.refl _)) (fitOfGap (.refl _)))

def Model.tower (M : Model) (j : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (M.input (j+1) p)).budget (.unary .succ (required (asserted j)))) := by
  have h := extendBound (M.room (Δ := Δ) (j+1) p) (fitOfGap (addComm _ _))
  have e := readRoot (Δ := Δ) (j+1) (.unary (M.fuel (j+1)) p) p
  exact replaceBound e.budget.symmEq (.refl _) (withinNext (withinNext (incBound h)))

def Model.startFunds (M : Model) (k : Nat) (driver : Program 3) (p : Term n) :
    let g := M.input k p
    Proof Δ (funds (header g).budget (here k driver g .zero).board (M.tree k p)) := by
  have e := readRoot (Δ := Δ) k (.unary (M.fuel k) p) p
  refine .conjIntro (Ordinary.startEntry (a := M.extra k (M.tree k p)) k driver e.pin ?_)
    (replaceBound e.budget.symmEq (.refl _) (withinNext (withinNext (withinNext (M.start k p)))))
  iterate 6 apply withinNext
  exact replaceBound (e.fuel.eqTrans (M.fuelEq k p)).symmEq (.refl _) (withinSelf _)

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
