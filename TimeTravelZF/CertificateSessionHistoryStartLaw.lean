import TimeTravelZF.CertificateSessionHistoryStartRules

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.StructuralStart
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
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Path.Retain Replay.SetReply.Ticket.MobilePair
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.LaunchScan (anyChild)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt
variable {pc x log labels tape w shelf ctx xs cs args vals certs f origin : Term n}


def facts (k : Nat) (g v table pc x log labels tape w shelf ctx xs cs : Term n) :=
  Formula.conj (.imp (TreeScan.enabled clashRule anyChild x ctx)
    (report k g v table pc x log labels tape w shelf ctx xs cs ctx xs cs (TreeScan.argument x)))
    (.conj (.imp (TreeScan.enabled splitRule anyChild x ctx)
      (splitFacts k g v table pc x log labels tape w shelf ctx xs cs))
      (.imp (TreeScan.enabled TreeScan.Inst.rule anyChild x ctx)
        (instFacts k g v table pc x log labels tape w shelf ctx xs cs)))

def law (k : Nat) (σ : Fin 13 → Term n) :=
  Formula.imp (initial k (σ 0) (σ 1) (σ 2) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12))
    (facts k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) (σ 11) (σ 12))

def proof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (law k σ) :=
  .impIntro (.conjIntro
    (.impIntro (clashRead (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    (.conjIntro
      (.impIntro (splitRead (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
      (.impIntro (instRead (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 13 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,initial,facts,splitFacts,instFacts,report,Formula.subst,
    Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry.subHolds,Term.subst]
  (subst_formulas ArithmeticSeed.rows WidthScan.valid Env.live TreeScan.enabled Travel.mem
    splitFacts instFacts)
  all_goals simp only [Generate.decode,History.header,Env.obj,Env.get,hd,tl,Travel.pair,fst,snd,Formula.subst,Term.subst_one,
    Term.subst_zero,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,History.numberSubst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 13 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.StructuralStart
