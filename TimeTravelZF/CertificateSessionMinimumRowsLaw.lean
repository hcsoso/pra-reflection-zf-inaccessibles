import TimeTravelZF.CertificateSessionMinimumRows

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

def law (k : Nat) (A : Aux.F) (σ : Fin 4 → Term n) :=
  let t := σ 3
  Formula.imp (itemOutput k (σ 0) (σ 1) (σ 2) t)
    (.imp (Service.Least.Search.bodyMatches A
      (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t)))))
      (dataAt k A (σ 0) (σ 1) (σ 2) t))

def proof (k : Nat) (A : Aux.F) : Proof [] (law k A Term.var) :=
  .impIntro (.impIntro (rebuild (k := k) (g := .var 0) (v := .var 1)
    (table := .var 2) (t := .var 3) A (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem lawSub (k : Nat) (A : Aux.F) (σ : Fin 4 → Term n) :
    (law k A Term.var).subst σ = law k A σ := by
  simp only [law,Formula.subst,outputSub,Term.subst,dataAt]
  (subst_formulas Service.Least.Search.bodyMatches Minimum.Gate.matchesRow
    dataAt ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned Vault.checked
    Service.Least.formulas Service.Least.replies Service.Least.certificates Minimum.Reply.base)
  all_goals simp only [History.numberSubst,Service.Least.Output.substRebuild,Generate.decode,History.header,History.seriesSubst,Travel.pair,TreeScan.push,Travel.size,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2} (A : Aux.F)
    (bound : Slot.formulaPeak (law k A Term.var) < S.arity)
    (σ : Fin 4 → Term n) : Procedure S Δ (law k A σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k A) bound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
