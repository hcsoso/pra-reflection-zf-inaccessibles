import TimeTravelZF.CertificateSessionMinimumMajorantRowsPair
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

open TreeScan.Library.Encode (val)
open Source.Quote (form num)
open Script.Scan Lowering
open Minimum ( literal numeralStep)
attribute [local irreducible] Arithmetic.Certificate.term

def entryArgs (r : Term n) := Travel.pair (val (num (.var 0))) r
def entryTrial (i r : Term n) :=
  tagTerm 11 (joinCode 9 (joinCode 7 (val (num (.var 0))) (literal i)) r)
def entryForm (i j u r : Term n) :=
  Formula.imp (Internal.lower j (.unary .succ i))
    (Travel.slot (TreeScan.push u (Travel.mapped Minimum.entryCode (.unary Lists.indices j) (entryArgs r)))
      (.unary .succ i) (Exit.neg (entryTrial i r)))

def entryRead (i r : Term n) :
    Proof Δ (.eq (.binary Minimum.entryCode i (entryArgs r)) (Exit.neg (entryTrial i r))) := by
  let ys := Path.binaryArgs i (entryArgs r)
  have a : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (entryArgs r)) := .equation (.proj 1 ys)
  have lit := binaryComp (Internal.walk numeralStep) _ _ ys a
    (fixedEq 1 (.equation (.zero ys)))
  have test := fixedEq 7 (binaryComp .pairCode _ _ ys
    ((unaryComp .leftCode _ ys b).eqTrans (pairFields.left _ _)) lit)
  exact fixedEq 8 (fixedEq 11 (fixedEq 9 (binaryComp .pairCode _ _ ys test
    ((unaryComp .rightCode _ ys b).eqTrans (pairFields.right _ _)))))

def entrySchema (i j u r : Term n) : Proof [] (entryForm i j u r) := by
  refine .impIntro ?_
  have lt : Proof [Internal.lower j (.unary .succ i)] (Internal.lower j (.unary .succ i)) :=
    .logical (.premise .zero)
  exact Track.behind u ((mappedSlot Minimum.entryCode (entryArgs r) (rangeSlot lt)).eqTrans
    (mapOne .succ (entryRead i r)))

theorem restSmall : Small (fun A => Minimum.rest (n := n) A) := by
  apply Below.generated
  apply Produces.quote
  apply Arithmetic.Certificate.GateCode.Generates.quoted
    (x := Arithmetic.Certificate.BinderCode.raiseN (.var 0))
  intro A
  exact Arithmetic.Certificate.BinderCode.raiseNEq (x := .var 0) (C := A) rfl

theorem entrySlotBound (i j : Term n) :
    Der (fun A => .imp (Internal.lower j (.unary .succ i))
      (Travel.slot (Minimum.contextAt A j) (.unary .succ i) (Exit.neg (Minimum.trial A i)))) := by
  let σ (A : Aux.F) : Fin 4 → Term n := Fin.cases i
    (Fin.cases j (Fin.cases (Minimum.receiver A) (Fin.cases (Minimum.rest A) Fin.elim0)))
  have h : ∀ l, Small (fun A => σ A l) :=
    Fin.cases (Below.constant (Arithmetic.Certificate.term i)) (Fin.cases (Below.constant (Arithmetic.Certificate.term j)) (Fin.cases GateTest.receiver
      (Fin.cases restSmall (fun l => Fin.elim0 l))))
  have p := Der.fixed (σ := σ) (entrySchema (.var 0) (.var 1) (.var 2) (.var 3)) h
  simp only [entryForm,Internal.lower,Travel.slot,TreeScan.push,Travel.mapped,entryArgs,Travel.pair,
    Exit.neg,entryTrial,joinCode,Minimum.literal,tagTerm,val,History.numberSubst,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  exact p

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
