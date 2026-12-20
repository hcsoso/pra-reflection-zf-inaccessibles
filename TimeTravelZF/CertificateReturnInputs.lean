import TimeTravelZF.CertificateReturnStart

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded



open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (launchQueue contents stored)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → branchWord

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming Base → StartData, ordinaryAt → seedAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Travel.Reindex (compiledTable)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → sourceSite
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
namespace Ports
variable (P : Ports) (k : Nat)


def returnInputs {d : Nat} (room : Return.Room k (P.slots k d))
    (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (M : Model) (p : Term m) (src : History.Row m)
    (t log labels tape w₀ shelf xs cs f orig : Term m)
    (ready : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (History.ready k (History.header (M.input k p)) src)))
    (grade : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (Formula.eq src.grade .one)))
    (files : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (carriedAt M (P.scanner k d) p k (History.header (M.input k p)) src t labels tape log shelf)))
    (sites : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (oldSites (Frozen.admitted M k) log)))
    (items : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (seedRows k (History.header (M.input k p)).budget t src.log src.board log labels tape w₀ (twin (Travel.Exit.neg f) f) xs cs))) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (Return.initial M k (P.tickets k d) (P.replies k d) (P.scanner k d) p src t log labels tape w₀ shelf xs cs f orig)) := by
  let F_ready := History.ready k (History.header (M.input k p)) src
  let F_grade := Formula.eq src.grade .one
  let F_files := carriedAt M (P.scanner k d) p k (History.header (M.input k p)) src t labels tape log shelf
  let F_sites := oldSites (Frozen.admitted M k) log
  let F_items := seedRows k (History.header (M.input k p)).budget t src.log src.board log labels tape w₀ (twin (Travel.Exit.neg f) f) xs cs
  let target := Return.initial M k (P.tickets k d) (P.replies k d) (P.scanner k d) p src t log labels tape w₀ shelf xs cs f orig
  have rule : Procedure (P.slots k d) [] (.imp F_ready (.imp F_grade (.imp F_files (.imp F_sites (.imp F_items target))))) := by
    refine (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
    exact Return.start (M := M) (p := p) (src := src) (tab := t) (log := log)
      (labels := labels) (tape := tape) (w₀ := w₀) (shelf := shelf) (vs := xs) (cs := cs)
      (scanner := P.scanner k d) (f := f) room (P.tickets k d) (P.replies k d)
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)) orig
  have r := Template.Row.history (rule.run ok v G) (Inaccessible.Induction.language k)
  exact (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply r ready) grade) files) sites) items)

end Ports
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
