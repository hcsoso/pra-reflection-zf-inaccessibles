import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementRun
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

def targetAt (src : Bool) (a d v : Term n) :=
  Term.binary (Library.Partial.Walk.op src) a (.binary .pairCode d v)

def act {a r u d v : Term n} (src : Bool) (b : Term n) (h : Proof Δ (permit a r u d v)) :
    Proof Δ (.eq (Library.Partial.Walk.result src b r u) (targetAt src b d v)) :=
  mapTwo _ (.refl _) (mapTwo .pairCode h.conjRight.conjRight.conjLeft h.conjRight.conjRight.conjRight)

def atomRule (src : Bool) (j : Nat) (hj : j < 5) (a r u d v : Term n) : Proof []
    (go src (tagTerm j a) (tagTerm j .zero) r u d v) := by
  exact .impIntro (Library.Partial.Walk.atom src j hj a r u)

def rowClose (a b r u d v : Term n) : Proof []
    (go true (joinCode 5 a b) (tagTerm 5 (targetAt true a d v)) r u d v) := by
  refine .impIntro ?_
  have h : Proof [permit (joinCode 5 a b) r u d v] (permit (joinCode 5 a b) r u d v) := here
  have p := Library.Partial.Walk.data (Δ := [permit (joinCode 5 a b) r u d v]) true 5
    (.binary .pairCode a b) r u
  have rowData := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
  exact (Library.Partial.Walk.rowEq true _ r u rowData).eqTrans
    (mapTwo .nodeCode (.refl _) (act true a h))

def rowOpen (a b r u d v : Term n) : Proof []
    (.imp (.eq (targetAt false a d v) b) (go false (tagTerm 5 a) (tagTerm 5 b) r u d v)) := by
  refine .impIntro (.impIntro ?_)
  have h : Proof [permit (tagTerm 5 a) r u d v,.eq (targetAt false a d v) b]
      (permit (tagTerm 5 a) r u d v) := here
  exact (Library.Partial.Walk.rowEq false _ r u (Library.Partial.Walk.data false 5 a r u)).eqTrans
    (mapTwo .nodeCode (.refl _) ((act false a h).eqTrans prior))

def pairRule (src : Bool) (j : Nat) (hj : j = 6 ∨ j = 7) (a b c e r u d v : Term n) : Proof []
    (.imp (.eq (targetAt src a d v) c) (.imp (.eq (targetAt src b d v) e)
      (go src (joinCode j a b) (joinCode j c e) r u d v))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  have h : Proof [permit (joinCode j a b) r u d v,.eq (targetAt src b d v) e,.eq (targetAt src a d v) c]
      (permit (joinCode j a b) r u d v) := here
  exact (Library.Partial.Walk.terms src j hj _ _ r u).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode ((act src a h).eqTrans earlier)
      ((act src b h).eqTrans prior)))

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
