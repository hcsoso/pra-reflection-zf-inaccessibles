import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementLift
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


namespace AgreementCost
open TreeScan.Library.Partial.Walk (entry run)
open TreeScan.Library.Partial


open Arithmetic.Certificate.Majorant.NegLift (Syntax Plan)


attribute [local irreducible] Arithmetic.Certificate.term
variable {p : Aux.F → Position n} {f : Aux.F → Aux.F} {src : Bool}
variable {w x : Aux.F → Term n}

open Cert.Vault.Correspondence (agreement)

theorem receiver (s : Shifting n) (w j : Term n) :
    Der (fun A => agreement (Minimum.frame w j) w (Minimum.liftedGoal A) (Minimum.goal A)) := by
  have h := codeEq (w := fun _ => Minimum.frame w j) syntaxLifted (.constant _)
  have q := labelLift s w j 0 syntaxGoal
  have r := codeEq (w := fun _ => w) syntaxGoal (.constant _)
  have e := (readTag 11 (readVal (n := n) (codePrice syntaxBody))).out
  have last := Equal.binary (Library.Partial.Walk.run true) e
    (Equal.fixed (Proof.refl (Env.nums w)))
  exact (h.trans (q.trans (r.symm.trans last))).cert

theorem remove (op : Opening n) (s : Shifting n) (w i j : Term n) :
    Der (fun A => agreement (Minimum.frame (Minimum.frame w j) i) (Minimum.frame w i)
      (Minimum.rest A) (val (form A))) := by
  have e := liftRest s w j
  have l := openRun (w := fun _ => Minimum.frame w j) (x := fun _ => i)
    (openLeaves op) syntaxRest (.constant _) (.constant _) e.src
  have r := openRun (w := fun _ => w) (x := fun _ => i)
    (openLeaves op) inputSyntax (.constant _) (.constant _) e.dst
  have mid := Equal.binary (Library.Partial.Walk.run false) e (.fixed (.refl i))
  have a := codeEq (w := fun _ => Minimum.frame (Minimum.frame w j) i) syntaxRest (.constant _)
  have b := codeEq (w := fun _ => Minimum.frame w i) inputSyntax (.constant _)
  exact (a.trans (l.symm.trans (mid.trans (r.trans b.symm)))).cert

theorem openedDer (op : Opening n) {u : Aux.F → Aux.F} {w i : Aux.F → Term n}
    (hu : Syntax u) (hw : Small w) (hi : Small i) :
    Der (fun A => .eq (Library.Partial.Walk.opened
      (tl (Library.Partial.Walk.code (w A) (tagTerm 11 (val (form (u A)))))) (i A))
      (Library.Partial.Walk.code (Env.extended true (w A) (i A)) (val (form (u A))))) :=
  (openedBound op hu hw hi).cert

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
