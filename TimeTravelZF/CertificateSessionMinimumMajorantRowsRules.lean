import TimeTravelZF.CertificateSessionMinimumMajorantRowsAtom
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

namespace LiftRows
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Replay.SetReply.Ticket.MobilePair
open Vault.Lower Path.Retain
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term



theorem rules (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) :
    Lift.Rules (plan n) (result G k ρ) := by
  refine ⟨atomRule G k ρ,?_,?_,?_⟩
  · intro u z σ w hu hs hz ht cost l r
    have hw := Frame.smallOfCost (w := w) cost
    have src := pairBound (n := n) hs ht
    have dst := pairBound (n := n) hu hz
    have a := Lift.rebuildSmall hu hw.ls.v hw.ls.x hw.ls.c
    have b := Lift.rebuildSmall hz hw.rs.v hw.rs.x hw.rs.c
    have p := forkBound G k ρ hw src.src dst.src (readVal (n := n) (codePrice hs)).out.src
      (readVal (n := n) (codePrice hu)).out.src (readVal (n := n) (codePrice ht)).out.src
      (readVal (n := n) (codePrice hz)).out.src a b
    have q := useLaw (useLaw (useLaw (useLaw p src.cert) dst.cert) l) r
    exact q
  · intro u σ w hu hs cost l
    have hw := Frame.smallOfCost (w := w) cost
    have child := hw.bs false
    have src := readVal (n := n) (codePrice hs)
    have dst := readVal (n := n) (codePrice hu)
    have s := (readTag 10 src).out
    have d := (readTag 10 dst).out
    have a := Lift.rebuildSmall hu child.v child.x child.c
    have p := objBound G k ρ hw s.src d.src src.out.src dst.out.src a
    exact useLaw (useLaw (useLaw p s.cert) d.cert) l
  · intro u σ w hu hs cost l
    have hw := Frame.smallOfCost (w := w) cost
    have child := hw.bs true
    have src := readVal (n := n) (codePrice hs)
    have dst := readVal (n := n) (codePrice hu)
    have s := (readTag 11 src).out
    have d := (readTag 11 dst).out
    have a := Lift.rebuildSmall hu child.v child.x child.c
    have p := numBound G k ρ hw s.src d.src src.out.src dst.out.src a
    exact useLaw (useLaw (useLaw p s.cert) d.cert) l

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
