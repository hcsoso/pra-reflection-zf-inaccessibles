import TimeTravelZF.CertificateSessionMinimumMajorantRowsSubst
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



set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem forkBound (G : TagReturn.Guard) (k : Nat) (ρ : Program 2)
    {w : Aux.F → Frame n} {src dst sl dl sr dr a b : Aux.F → Term n}
    (hw : Frame.Small w) (hsrc : Small src) (hdst : Small dst) (hsl : Small sl) (hdl : Small dl) (hsr : Small sr) (hdr : Small dr) (ha : Small a) (hb : Small b) :
    Der (fun A => fork G k ρ (w A) (src A) (dst A) (sl A) (dl A) (sr A) (dr A) (a A) (b A)) := by
  let σ (A : Aux.F) : Fin 19 → Term n :=
    Fin.cases (w A).y (
    Fin.cases (w A).v (
    Fin.cases (w A).x (
    Fin.cases (w A).c (
    Fin.cases (w A).N (
    Fin.cases (w A).p (
    Fin.cases (w A).s (
    Fin.cases (w A).log (
    Fin.cases (w A).labels (
    Fin.cases (w A).tape (
    Fin.cases (w A).bound (
    Fin.cases (src A) (
    Fin.cases (dst A) (
    Fin.cases (sl A) (
    Fin.cases (dl A) (
    Fin.cases (sr A) (
    Fin.cases (dr A) (
    Fin.cases (a A) (
    Fin.cases (b A) (Fin.elim0)))))))))))))))))))
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases hw.y (
    Fin.cases hw.v (
    Fin.cases hw.x (
    Fin.cases hw.c (
    Fin.cases hw.N (
    Fin.cases hw.p (
    Fin.cases hw.s (
    Fin.cases hw.log (
    Fin.cases hw.labels (
    Fin.cases hw.tape (
    Fin.cases hw.bound (
    Fin.cases hsrc (
    Fin.cases hdst (
    Fin.cases hsl (
    Fin.cases hdl (
    Fin.cases hsr (
    Fin.cases hdr (
    Fin.cases ha (
    Fin.cases hb (fun i => Fin.elim0 i)))))))))))))))))))
  have p := Der.fixed (σ := σ) (forkProof G k ρ ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10⟩
    (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17) (.var 18)) h
  simp only [fork,Formula.subst,claimSub,buildSub,leftSub,rightSub,bindSub,
    joinCode,tagTerm,Travel.pair,TreeScan.push,History.numberSubst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  simp only [Frame.sub,Term.subst] at p
  exact p

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
