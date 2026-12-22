import TimeTravelZF.CertificateScanTableGateStages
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

def siteTest (Γ : Aux.Ctx) : Aux.Tree → Option (Program 2)
  | .bankExists => some Numeric.FreshBank.siteKey
  | .commonRoof .. => some Numeric.Common.siteKey
  | .least x y => some (Numeric.LeastLeaf.Op.siteKey (⟨x,y⟩) Γ)
  | .regular x y => some (Numeric.RegularLeaf.Op.siteKey (⟨x,y⟩) Γ)
  | .rowUp x y z => some (Numeric.UpRow.Op.siteKey (⟨x,y,z⟩) Γ)
  | .bankSupply x y => some (Numeric.SupplyRow.Op.siteKey (⟨x,y⟩) Γ)
  | .bankMember x y => some (Numeric.DownLeaf.Op.siteKey (.bank x y) Γ)
  | .rowDown x y z => some (Numeric.DownLeaf.Op.siteKey (.down x y z) Γ)
  | .predCases x => some (Numeric.GapLeaf.Op.siteKey (.split x) Γ)
  | .makeGap x y => some (Numeric.GapLeaf.Op.siteKey (.make x y) Γ)
  | .readGap x y => some (Numeric.GapLeaf.Op.siteKey (.read x y) Γ)
  | .trans i j l => some (Numeric.GraphLeaf.Step.siteKey (.trans i j l) Γ)
  | .edge i j => some (Numeric.GraphLeaf.Step.siteKey (.edge i j) Γ)
  | .cover i j => some (Numeric.GraphLeaf.Step.siteKey (.cover i j) Γ)
  | .refl i => some (Numeric.GraphLeaf.Step.siteKey (.refl i) Γ)
  | .eqCoord i j l => some (Numeric.GraphLeaf.Step.siteKey (.coord i j l) Γ)
  | .eqMember i j l => some (Numeric.GraphLeaf.Step.siteKey (.left i j l) Γ)
  | .eqContainer i j l => some (Numeric.GraphLeaf.Step.siteKey (.right i j l) Γ)
  | _ => none

def testOf (s : Site) := siteTest s.gamma s.tree

def quotedHit {s : Site} (h : Quoted.At k Δ u s) (eq : testOf s = some p) :
    Proof Δ (Formula.eq (.unary (Numeric.Menu.gate p) u) .one) := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [testOf,siteTest,Option.some.injEq] at eq <;> try contradiction
  case bankExists =>
    subst p
    exact Numeric.FreshBank.recognized (Numeric.FreshBank.quoted h)
  case commonRoof =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.Common.detect _ _).give (Numeric.Common.quoted h))
  case least x y =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.LeastLeaf.Op.detect (⟨x,y⟩) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case regular x y =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.RegularLeaf.Op.detect (⟨x,y⟩) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case rowUp x y z =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.UpRow.Op.detect (⟨x,y,z⟩) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case bankSupply x y =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.SupplyRow.Op.detect (⟨x,y⟩) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case bankMember x y =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.DownLeaf.Op.detect (.bank x y) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case rowDown x y z =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.DownLeaf.Op.detect (.down x y z) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case predCases x =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GapLeaf.Op.detect (.split x) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case makeGap x y =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GapLeaf.Op.detect (.make x y) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case readGap x y =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GapLeaf.Op.detect (.read x y) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case trans i j l =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.trans i j l) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case edge i j =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.edge i j) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case cover i j =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.cover i j) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case refl i =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.refl i) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case eqCoord i j l =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.coord i j l) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case eqMember i j l =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.left i j l) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))
  case eqContainer i j l =>
    subst p
    exact (Numeric.Menu.gateEq _ _).eqTrans
      ((Numeric.GraphLeaf.Step.detect (.right i j l) Γ (Read.subject u) (Read.context u)).give
        (.conjIntro h.eq h.same.symmEq))

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
