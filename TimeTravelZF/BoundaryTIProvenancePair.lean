import TimeTravelZF.BoundaryTIProvenanceRelabel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}

def siteAt (k : Nat) (N tab p b g : Term n) : Tower.Site n :=
  ⟨k,N,tab,p,b,g,size g⟩

def stageAt (k : Nat) (N tab p b g i : Term n) :=
  siteAt k N tab (Series.Dynamic.pagesAt k N p b i) (Series.Dynamic.boardAt k N p b i) g

def transitPair (h : Proof Δ (moving k N tab p b g u f x c a l)) :
    Proof Δ (transit (stageAt k N tab p (debit b) g .one) u f x c a l) := by
  have paid := chargeTransit (G := siteAt k N tab p b g) h
  have first := roofTransit .zero paid
  have mid := relabel (Series.Dynamic.initialPages k N p (debit b) (Δ := Δ)).symmEq
    (Series.Dynamic.initialBoard k N p (debit b)).symmEq
    (k := k) (N := N) (tab := tab) (g := g) (u := u) (f := f) (x := x)
    (c := c) (a := a) (l := l) first
  have last := roofTransit .one (G := stageAt k N tab p (debit b) g .zero) mid
  exact relabel (Series.Dynamic.nextPages k N p (debit b) .zero).symmEq
    (Series.Dynamic.nextBoard k N p (debit b) .zero).symmEq
    (k := k) (N := N) (tab := tab) (g := g) (u := u) (f := f) (x := x)
    (c := c) (a := a) (l := l) last

def allocated (k : Nat) (N p b : Term n) : Tower.PairData n :=
  let q := debit b
  ⟨Series.Dynamic.point k q .zero,Initial.markAt k N p q .zero,
   Initial.pivotAt k N p q .zero,TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Roofs.tick p .zero,
   Initial.clockAt k N p q .zero⟩

def pinDebit (h : Proof Δ (.eq (pointer b) .zero)) :
    Proof Δ (.eq (pointer (debit b)) .zero) := by
  have e := pairFields.right (Γ := Δ) (fst b)
    (Travel.pair (parts b) (Travel.pair (companions b) (Travel.pair (charge b) (pointer b))))
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have s := (mapOne .rightCode r).eqTrans (pairFields.right _ _)
  exact (mapOne .rightCode s).eqTrans ((pairFields.right _ _).eqTrans h)

def allocate (N tab p g : Term n)
    (pin : Proof Δ (.eq (pointer b) .zero))
    (wide : Proof Δ (Internal.lower (width k b) .one)) :
    Proof Δ (.conj ((allocated k N p b).ready (stageAt k N tab p (debit b) g .one))
      (Internal.lower (allocated k N p b).key .one)) := by
  have e := (addZero (Δ := Δ) (width k (debit b))).eqTrans (Frame.debitWidth k b)
  exact .conjIntro (Initial.physicalPair N p .zero (pinDebit pin))
    (replaceBound e.symmEq (.refl _) wide)

end TimeTravelZF.Inaccessible.Induction.Provenance
