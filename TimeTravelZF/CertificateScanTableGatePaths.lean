import TimeTravelZF.CertificateScanTableGateTests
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

def testedPart {s : Site} (cat : M.catalogue = Volume.bodies book)
    (loc : Listed k book s) (ok : s.Valid) (eq : testOf s = some p) :
    Part p (stock root).entry.key := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [testOf,siteTest,Option.some.injEq] at eq <;> try contradiction
  case bankExists => subst p; exact viaBank root
  case commonRoof => subst p; exact viaRoof root
  case least x y =>
    subst p
    exact (partLeast (rest := rest) root (op := ⟨x,y⟩)
      cat loc ok.2).thenAt (via0 root)
  case regular x y =>
    subst p
    exact (partRegular (rest := rest) (stage0 root) (op := ⟨x,y⟩)
      loc ok.2).thenAt (via1 root)
  case rowUp x y z =>
    subst p
    exact (partUpRow (rest := rest) (stage1 root) (op := ⟨x,y,z⟩)
      loc ok.2).thenAt (via2 root)
  case bankSupply x y =>
    subst p
    exact (partSupplyRow (rest := (Numeric.UpRow.plan rest)) (stage2 root) (op := ⟨x,y⟩)
      loc ok.2).thenAt (via3 root)
  case bankMember x y =>
    subst p
    exact (partDownLeaf (rest := (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) (stage5 root) (op := .bank x y)
      loc ok.2).thenAt (via6 root)
  case rowDown x y z =>
    subst p
    exact (partDownLeaf (rest := (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) (stage5 root) (op := .down x y z)
      loc ok.2).thenAt (via6 root)
  case predCases x =>
    subst p
    exact (partGapLeaf (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 root) (op := .split x)
      loc ok.2).thenAt (via7 root)
  case makeGap x y =>
    subst p
    exact (partGapLeaf (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 root) (op := .make x y)
      loc ok.2).thenAt (via7 root)
  case readGap x y =>
    subst p
    exact (partGapLeaf (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 root) (op := .read x y)
      loc ok.2).thenAt (via7 root)
  case trans i j l =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .trans i j l)
      loc ok.2).thenAt (via10 root)
  case edge i j =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .edge i j)
      loc ok.2).thenAt (via10 root)
  case cover i j =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .cover i j)
      loc ok.2).thenAt (via10 root)
  case refl i =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .refl i)
      loc ok.2).thenAt (via10 root)
  case eqCoord i j l =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .coord i j l)
      loc ok.2).thenAt (via10 root)
  case eqMember i j l =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .left i j l)
      loc ok.2).thenAt (via10 root)
  case eqContainer i j l =>
    subst p
    exact (partGraphLeaf (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 root) (op := .right i j l)
      loc ok.2).thenAt (via10 root)

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
