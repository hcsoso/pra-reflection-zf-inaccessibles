import TimeTravelZF.CertificateScanTablePaths

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n}

def read (es : List Index.Key) (u y z : Term n) :=
  Dynamic.Session.UnaryRead.readAt (Index.lookup es) (Read.subject u) (Read.context u) y z

def law (es : List Index.Key) (u y z : Term n) :=
  Formula.imp (excluded base u)
    (.imp (absent u (leaves es)) (read es u y z).neg)

def identify {e : Index.Key} (mem : e ∈ Index.entries)
    (same : Proof Δ (.eq (TreeScan.ctx (Read.subject u)) (Read.context u)))
    (hit : Proof Δ (.eq (Read.subject u) (Index.address e))) :
    Proof Δ (located u e) := by
  obtain ⟨j,p⟩ := e
  exact .conjIntro (hit.eqTrans (Index.exactAddress (Index.readValid mem).1)) same

def proof (es : List Index.Key) (subset : es ⊆ Index.entries)
    (u y z : Term n) : Proof [] (law es u y z) := by
  let Γ := [read es u y z, absent u (leaves es), excluded base u]
  have h : Proof Γ (read es u y z) := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (Index.elim (x := Read.subject u) (l := y) (r := z)
    es (.conjRight h) ?_)))
  intro e mem
  refine .impIntro (refuteSite (u := u) subset mem
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) ?_)
  exact identify (subset mem) (PRA.under _ (.conjLeft h)) assumeEq

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
