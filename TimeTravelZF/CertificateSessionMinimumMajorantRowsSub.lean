import TimeTravelZF.CertificateSessionMinimumMajorantRowsPrepare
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

def schema (k : Nat) (σ : Fin 8 → Term n) :=
  assembleLaw k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 9000000 in
theorem prepareSub (k : Nat) (σ : Fin 8 → Term n) :
    (prepared k (.var 0) (.var 1) (.var 2) (.var (n := 8) 3)).subst σ =
      prepared k (σ 0) (σ 1) (σ 2) (σ 3) := by
  (subst_formulas prepared SetReply.certified Shelf.valid Vault.Lower.safeTree Vault.checked)
  all_goals simp only [History.numberSubst,Generate.decode,History.header,History.seriesSubst,
    Travel.pair,TreeScan.push,Travel.size,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 9000000 in
theorem schemaSub (k : Nat) (σ : Fin 8 → Term n) :
    (schema k Term.var).subst σ = schema k σ := by
  simp only [schema,assembleLaw,Formula.subst,outputSub,prepareSub,Term.subst]
  (subst_formulas premise regularPart vaultPart proposed ArithmeticSeed.rows Shelf.valid Tail.checks
    Deep.aligned Vault.checked Service.Least.replies Minimum.Reply.base)
  all_goals simp only [History.numberSubst,Generate.decode,History.header,History.seriesSubst,
    Travel.pair,TreeScan.push,Travel.size,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
