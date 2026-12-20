import TimeTravelZF.CertificatePolicyDirect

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → sourceSite
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
namespace Ports
variable (P : Ports) (k : Nat)


def launchInputs {d : Nat} (h : launchLimit k ≤ d)
    (ok : (P.slots k d).Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (M : Model) (p : Term m) (src : History.Row m)
    (t pc x log labels tape w₀ shelf ctx xs cs : Term m)
    (ready : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (History.ready k (History.header (M.input k p)) src)))
    (files : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (carriedAt M (P.scanner k d) p k (History.header (M.input k p)) src t labels tape log shelf)))
    (sites : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (oldSites (Frozen.admitted M k) log)))
    (items : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (seedRows k (History.header (M.input k p)).budget t src.log src.board log labels tape w₀ ctx xs cs)))
    (site : HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0)
      ((P.slots k d).form σ (sourceSite M k (P.scanner k d) p t pc x w₀ ctx src)))
    (body : HistoryRow (Inaccessible.Induction.language k) Δ (.unary .succ (.unary .succ w))
      (P.endScope M k (launchQueue k) d σ G
        (Travel.pair p (contents src labels log (branchWord pc x w₀ ctx xs cs log shelf))) t) bottom) :
    HistoryRow (Inaccessible.Induction.language k) Δ w (G.tail 0) bottom := by
  let a := Travel.pair p (contents src labels log (branchWord pc x w₀ ctx xs cs log shelf))
  let S := P.slots k d
  let F0 := History.ready k (History.header (M.input k p)) src
  let F1 := carriedAt M (P.scanner k d) p k (History.header (M.input k p)) src t labels tape log shelf
  let F2 := oldSites (Frozen.admitted M k) log
  let F3 := seedRows k (History.header (M.input k p)).budget t src.log src.board log labels tape w₀ ctx xs cs
  let F4 := sourceSite M k (P.scanner k d) p t pc x w₀ ctx src
  let target := Frozen.Registers.above M k (launchQueue k) (P.tickets k d) (P.replies k d)
    (P.scanner k d) a t .zero
  have rule : Procedure S [] (.imp F0 (.imp F1 (.imp F2 (.imp F3 (.imp F4 target))))) := by
    refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
    exact Direct.first (p := p) (src := src) (tab := t) (labels := labels) (tape := tape)
      (log := log) (shelf := shelf) (w₀ := w₀) (ctx := ctx) (vs := xs) (cs := cs) (M := M)
      (pc := pc) (x := x) (scanner := P.scanner k d) (P.loadRoom k h) (P.tickets k d) (P.replies k d)
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  have r := Row.history (rule.run ok v G) (Inaccessible.Induction.language k)
  have top := ((((HistoryRow.apply r ready).apply files).apply sites).apply items).apply site
  exact S.finish M k (launchQueue k) (P.tickets k d) (P.replies k d) (P.scanner k d)
    ok v u (P.room k d) (P.fits k d) a t top body

end Ports

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
