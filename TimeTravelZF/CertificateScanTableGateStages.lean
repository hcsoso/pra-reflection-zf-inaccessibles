import TimeTravelZF.CertificateScanTableGateTarget
import TimeTravelZF.BoundaryTIProvenanceFrozenCombined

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
variable {u : Term n} {k : Nat}

open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Grid Lowering

namespace NumberGate
variable {p t : Program 2} {a : Key}


open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Dynamic.Session.Prune (others)
variable {sites : List (Aux.F × Aux.Num)} {M : Model} {init : Program 1} {send : Program 3}


variable {book : Inaccessible.Induction.Transfer.Book}
variable {rest scanner : Program 3}
open Frozen.Registers (Listed)
open Blocked
open Blocked.Complete
variable (root : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)

def via10 : Part (stage10 root).key (stock root).entry.key :=
  stockBase (rest := (Numeric.GraphLeaf.graph (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))))) (stage10 root) (ArithmeticLeaf.libraryStock book k)
    (ArithmeticLeaf.validStock book k)

def via9 : Part (stage9 root).key (stock root).entry.key :=
  (atBase (stage9 root) (GraphLeaf.load M k init (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) scanner)
    (Indexed.keys Numeric.GraphLeaf.extract book k)).thenAt (via10 root)

def via8 : Part (stage8 root).key (stock root).entry.key :=
  (Part.back (GraphSource.handler (sites₀ := Volume.sites book) .trans M k init (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) scanner).key (stage8 root).key).thenAt (via9 root)

def via7 : Part (stage7 root).key (stock root).entry.key :=
  (Part.back (GraphSource.handler (sites₀ := Volume.sites book) .edge M k init (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) scanner).key (stage7 root).key).thenAt (via8 root)

def via6 : Part (stage6 root).key (stock root).entry.key :=
  (atBase (stage6 root) (GapLeaf.load M k init (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) scanner)
    (Indexed.keys Numeric.GapLeaf.extract book k)).thenAt (via7 root)

def via5 : Part (stage5 root).key (stock root).entry.key :=
  (atBase (stage5 root) (DownLeaf.load M k init (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))) scanner)
    (Indexed.keys Numeric.DownLeaf.extract book k)).thenAt (via6 root)

def via4 : Part (stage4 root).key (stock root).entry.key :=
  (Part.back (Roof.handler (sites₀ := Volume.sites book) M k init (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))) scanner).key (stage4 root).key).thenAt (via5 root)

def via3 : Part (stage3 root).key (stock root).entry.key :=
  (Part.back (Bank.handler (sites₀ := Volume.sites book) M k init (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)) scanner).key (stage3 root).key).thenAt (via4 root)

def via2 : Part (stage2 root).key (stock root).entry.key :=
  (atBase (stage2 root) (SupplyRow.load M k init (Numeric.UpRow.plan rest) scanner)
    (Indexed.keys Numeric.SupplyRow.extract book k)).thenAt (via3 root)

def via1 : Part (stage1 root).key (stock root).entry.key :=
  (atBase (stage1 root) (UpRow.load M k init rest scanner)
    (Indexed.keys Numeric.UpRow.extract book k)).thenAt (via2 root)

def via0 : Part (stage0 root).key (stock root).entry.key :=
  (atBase (stage0 root) (Regular.load M k init rest scanner)
    (Indexed.keys Numeric.RegularLeaf.extract book k)).thenAt (via1 root)

def viaRoot : Part root.key (stock root).entry.key :=
  (atBase root (Least.load M k init rest scanner)
    (Indexed.keys Numeric.LeastLeaf.extract book k)).thenAt (via0 root)

def viaBank : Part Numeric.FreshBank.siteKey (stock root).entry.key :=
  (Part.front Numeric.FreshBank.siteKey (stage3 root).key).thenAt (via4 root)

def viaRoof : Part Numeric.Common.siteKey (stock root).entry.key :=
  (Part.front Numeric.Common.siteKey (stage4 root).key).thenAt (via5 root)

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
