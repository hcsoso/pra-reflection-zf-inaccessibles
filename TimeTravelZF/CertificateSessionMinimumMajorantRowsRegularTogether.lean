import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularBound
import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularTrial
import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureInverse
import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementApply
import TimeTravelZF.CertificateSessionMinimumMajorantRowsVault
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

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan

open Service.Least (verified)
open Cert.Vault.Correspondence (agreement)
open Cert (pointer)
open NumericLift (rebuild castLink)
open Script.Scan TreeScan.Travel.Grid
open TreeScan.Library
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Arithmetic.Certificate.Majorant.Lift (Syntax Plan)
open Arithmetic.Certificate (term)

theorem regularBoundWith (k : Nat) (op : AgreementCost.Opening 4) (s : AgreementCost.Shifting 4) :
    Der (branchLaw regularPart k) := by
  have tests : RegularLift.Tests 4 := by
    intro u σ f s m q hu hs hf h₁ hm hq
    exact inverseTestsDer (σ := σ) hu hs hf h₁ hm hq
  exact RegularLift.bound k tests ⟨AgreementCost.remove op s,AgreementCost.trialBound s,
    AgreementCost.receiver s,fun w i => AgreementCost.openedDer op
      (w := fun _ => w) (i := fun _ => i) syntaxBody (.constant _) (.constant _)⟩

theorem rowsBoundWith (k : Nat) (op : AgreementCost.Opening 4) (s : AgreementCost.Shifting 4) :
    ∃ p : ∀ A, Proof [] (law k A Term.var), Below (fun A => Arithmetic.Certificate.arithmetic (p A)) :=
  proofFromParts k (regularBoundWith k op s) (vaultBound k)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
