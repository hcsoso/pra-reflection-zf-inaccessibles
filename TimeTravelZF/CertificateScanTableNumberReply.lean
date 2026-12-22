import TimeTravelZF.CertificateScanTableNumberMenu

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

theorem keyEq (entry : Blocked.Entry sites M k init send q) (rows : List Key) :
    (Blocked.build entry rows).key = menu q entry.key rows := by
  induction rows with
  | nil => rfl
  | cons a as ih =>
    change combine (Blocked.onKey (sites₀ := sites) M k init send q a).key
      (Blocked.build entry as).key = combine (test q a) (menu q entry.key as)
    rw [ih]
    cases a <;> rfl

def off (p : Program 2) (u : Term n) :=
  (Formula.eq (.unary (Numeric.Menu.gate p) u) .one).neg

def toGate (gt : 3 < slot.arity) (no : Procedure slot Δ (fires p u).neg) :
    Procedure slot Δ (off p u) := by
  refine .impElim (.impIntro (.impIntro ?_)) no
  exact .impElim (.logical (.premise (.succ .zero)))
    (.chainEq gt (.small gt (evaluateGate p u).symmEq) (.logical (.premise .zero)))

def splitMenu (gt : 3 < slot.arity) (rows : List Key)
    (no : Procedure slot Δ (off (menu q p rows) u)) :
    Procedure slot Δ (.conj (off p u) (noNumbers q u rows)) := by
  have h := quiet gt no
  exact join gt (toGate gt (tailOff gt rows h)) (allQuiet gt rows (fun _ e => e) h)

def replyLaw (r b : Program 3) (p : Program 2) (rows : List Key) (u : Term n) :=
  Formula.imp (off (menu (full r b) p rows) u)
    (.conj (off p u) (.imp (others (full r b) u) (.imp (outerMiss r b u)
      (.imp (absent u (ordinary finalSites)) (result r u)))))

def fromReply (gt : 3 < slot.arity) (r b : Program 3) (p : Program 2) (rows : List Key)
    (sub : keysOf finalSites ⊆ rows) (u : Term n) :
    Procedure slot Δ (.imp (remainingLaw r b u) (replyLaw r b p rows u)) := by
  refine .impIntro (.impIntro (join gt ?_ ?_))
  · exact toGate gt (tailOff (q := full r b) gt rows (quiet gt (.logical (.premise .zero))))
  · refine .impIntro (.impIntro ?_)
    refine .impElim (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ .zero)))) (.logical (.premise .zero))) ?_
    exact allQuiet (p := p) gt _ sub (quiet gt (.logical (.premise (.succ (.succ .zero)))))

def fromTable (gt : 3 < slot.arity) (r b : Program 3)
    (entry : Blocked.Entry sites M k init send (full r b))
    (book : Inaccessible.Induction.Transfer.Book) (u : Term n) :
    Procedure slot Δ (.imp (remainingLaw r b u)
      (.imp (off (Blocked.build entry (Volume.numbers book k)).key u)
        (.conj (off entry.key u) (.imp (others (full r b) u) (.imp (outerMiss r b u)
          (.imp (absent u (ordinary finalSites)) (result r u))))))) := by
  rw [keyEq]
  exact fromReply gt r b _ _ (keysCovered book k finalSubset) u

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
