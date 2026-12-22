
import TimeTravelZF.CertificateSessionMinimumMajorantRowsTag
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)


open Script.Scan Lowering
open Rename


attribute [local irreducible] Arithmetic.Certificate.term
variable {a b : Aux.F → E n}

def incFn : Program 1 := incP (.proj 0)
def binFn (m : Bool) : Program 2 := combineP m (.proj 0) (.proj 1)

def evalInc (j : Nat) (x : Term n) : Proof []
    (.eq (.unary incFn (tagTerm j x)) (incAt j x)) := by
  let ys : Fin 1 → Term n := Fin.cases (tagTerm j x) Fin.elim0
  have r : Proof [] (.eq (.app (.proj 0) ys) (tagTerm j x)) := .equation (.proj 0 ys)
  cases j with
  | zero =>
    exact takeZero _ _ _ _ ((Script.Scan.firstEq r).eqTrans (headEq _ _))
      (fixedEq 0 (unaryComp .succ _ _ ((Script.Scan.moreEq r).eqTrans (tailEq _ _))))
  | succ j => exact takeSucc _ _ _ _ ((Script.Scan.firstEq r).eqTrans (headEq _ _)) (fixedEq 2 r)


def evalBin (m : Bool) (j k : Nat) (x y : Term n) : Proof []
    (.eq (.binary (binFn m) (tagTerm j x) (tagTerm k y)) (combineAt m j k x y)) := by
  let ys : Fin 2 → Term n := Fin.cases (tagTerm j x) (Fin.cases (tagTerm k y) Fin.elim0)
  have g : Proof [] (.eq (.app (.proj 0) ys) (tagTerm j x)) := .equation (.proj 0 ys)
  have q : Proof [] (.eq (.app (.proj 1) ys) (tagTerm k y)) := .equation (.proj 1 ys)
  have node := fixedEq (Partial.key m) (binaryComp .pairCode _ _ ys g q)
  cases j with
  | succ j => exact takeSucc _ _ _ ys ((Script.Scan.firstEq g).eqTrans (headEq _ _)) node
  | zero =>
    refine takeZero _ _ _ ys ((Script.Scan.firstEq g).eqTrans (headEq _ _)) ?_
    cases k with
    | succ k => exact takeSucc _ _ _ ys ((Script.Scan.firstEq q).eqTrans (headEq _ _)) node
    | zero => exact takeZero _ _ _ ys ((Script.Scan.firstEq q).eqTrans (headEq _ _)) (fixedEq 0
        (binaryComp (op m) _ _ ys ((Script.Scan.moreEq g).eqTrans (tailEq _ _)) ((Script.Scan.moreEq q).eqTrans (tailEq _ _))))

theorem incCost (a : Aux.F → E n) (h : Small (fun A => Partial.encode (a A))) :
    Equal (fun A => .unary incFn (Partial.encode (a A))) (fun A => Partial.encode (inc (a A))) := by
  apply eqOfDer
  apply labels a
  intro j r hr he
  have hx := payloadSmall (t := fun A => a (r A)) (pull h hr) he
  let σ (A : Aux.F) : Fin 1 → Term n := Fin.cases (payloadOf (a (r A))) Fin.elim0
  have q := Der.fixed (σ := σ) (evalInc j (.var 0)) (Fin.cases hx (fun i => Fin.elim0 i))
  simp only [incAtEq]
  cases j <;> simpa only [partEq,he,incAt,tagTerm,Formula.subst,Term.subst_binary,
    Term.subst_unary,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,
    Nat.succ_ne_zero,ite_true,ite_false] using! q

theorem binCost (m : Bool) (a b : Aux.F → E n) (h : Small (fun A => Partial.encode (a A)))
    (l : Small (fun A => Partial.encode (b A))) :
    Equal (fun A => .binary (binFn m) (Partial.encode (a A)) (Partial.encode (b A)))
      (fun A => Partial.encode (Partial.combine m (a A) (b A))) := by
  apply eqOfDer
  apply labels a
  intro j r hr he
  apply labels (fun A => b (r A))
  intro k s hs ht
  have hx := pull (payloadSmall (t := fun A => a (r A)) (pull h hr) he) hs
  have hy := payloadSmall (t := fun A => b (r (s A))) (pull (pull l hr) hs) ht
  let σ (A : Aux.F) : Fin 2 → Term n :=
    Fin.cases (payloadOf (a (r (s A)))) (Fin.cases (payloadOf (b (r (s A)))) Fin.elim0)
  have q := Der.fixed (σ := σ) (evalBin m j k (.var 0) (.var 1))
    (Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)))
  simp only [combineAtEq]
  by_cases e : j = 0 ∧ k = 0 <;> simpa only [partEq,he,ht,combineAt,e,and_self,ite_true,
    ite_false,joinCode,tagTerm,Formula.subst,Term.subst_binary,Arithmetic.Certificate.Pattern.substNum,
    Term.subst,σ,Fin.cases_zero] using! q

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
