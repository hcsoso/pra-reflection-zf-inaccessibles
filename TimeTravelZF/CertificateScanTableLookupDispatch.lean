import TimeTravelZF.CertificateScanTableLookupSubst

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

def gather (gt : 3 < slot.arity) (es : List Index.Key)
    (cases : ∀ e ∈ es, Procedure slot Δ (located u e).neg) :
    Procedure slot Δ (absent u es) := by
  match es with
  | [] => exact .small gt (.refl _)
  | a :: es =>
    exact join gt (cases a (List.mem_cons_self ..))
      (gather gt es (fun e h => cases e (List.mem_cons_of_mem a h)))
termination_by structural es

def dispatch (gt : 3 < slot.arity) (es : List Index.Key) (subset : es ⊆ Index.entries)
    (bound : Slot.formulaPeak (schema es) < slot.arity) (scanner : Program 3)
    (off : Procedure slot Δ (excluded base u))
    (cases : ∀ e ∈ es, Quoted.remaining (target e).tree → Procedure slot Δ (located u e).neg) :
    Procedure slot Δ (TreeScan.enabled (Index.lookup es) scanner (Read.subject u) (Read.context u)).neg := by
  have gone : Procedure slot Δ (absent u (leaves es)) := by
    refine gather gt _ ?_
    intro e mem
    have p := List.mem_filter.mp mem
    exact cases e p.1 ((retained_iff _).mp p.2)
  exact ((instantiate (Δ := Δ) es subset bound u
    (.unary (TreeScan.scan scanner) (TreeScan.lhs (Read.subject u)))
    (.unary (TreeScan.scan scanner) (TreeScan.rhs (Read.subject u)))).impElim off).impElim gone

def noFixedHit (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (schema Index.entries) < slot.arity) (r : Program 3)
    (off : Procedure slot Δ (excluded base u))
    (cases : ∀ (j : Index.Idx) (p : List Bool) (s : Site), Reach (Index.start j) p s →
      s.Valid → Quoted.remaining s.tree → Procedure slot Δ
        (Volume.fromSite s (Read.subject u) (Read.context u)).neg) :
    Procedure slot Δ (TreeScan.enabled FixedBook.listRule (FixedBook.middle r)
      (Slot.registerNode u) (Slot.registerContext u)).neg := by
  refine dispatch gt Index.entries (fun _ h => h) bound (FixedBook.middle r) off ?_
  rintro ⟨j,p⟩ mem leaf
  have v := Index.readValid mem
  exact cases j p _ v.1 v.2 leaf

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
