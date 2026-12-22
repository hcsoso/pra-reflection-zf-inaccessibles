import TimeTravelZF.CertificateScanTableNumberGate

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


def combine (p t : Program 2) := Program.ifOne p p t

def eitherOff (gt : 3 < slot.arity)
    (off : Procedure slot Δ (fires (combine p t) u).neg) :
    Procedure slot Δ (.conj (fires p u).neg (fires t u).neg) := by
  have split (Γ : List (Formula n)) := Gates.choose (Δ := Γ) gt
    (Gates.selection (.refl (.app p (args u))) (.refl (.app p (args u))) (.refl (.app t (args u))))
  have left : Procedure slot Δ (fires p u).neg := by
    refine .impElim (.impIntro (.impIntro ?_)) off
    exact .impElim (.logical (.premise (.succ .zero)))
      (.chainEq gt ((split _).conjLeft.impElim (.logical (.premise .zero))) (.logical (.premise .zero)))
  refine join gt left (.impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) off) left)
  exact .impElim (.logical (.premise (.succ (.succ .zero))))
    (.chainEq gt ((split _).conjRight.impElim (.logical (.premise (.succ .zero))))
      (.logical (.premise .zero)))

def menu (q : Program 3) (p : Program 2) (rows : List Key) :=
  rows.foldr (fun a tail => combine (test q a) tail) p

def silentAt (gt : 3 < slot.arity) (rows : List Key) (mem : a ∈ rows)
    (off : Procedure slot Δ (fires (menu q p rows) u).neg) :
    Procedure slot Δ (holds q u a).neg := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem)
  | b :: bs =>
    have pair := eitherOff (p := test q b) (t := menu q p bs) gt off
    by_cases eq : a = b
    · subst b
      refine .impElim (.impIntro (.impIntro ?_)) pair.conjLeft
      exact .impElim (.logical (.premise (.succ .zero)))
        (.impElim (detect gt q a u) (.logical (.premise .zero)))
    · exact silentAt gt bs ((List.mem_cons.mp mem).resolve_left eq) pair.conjRight
termination_by structural rows

def allQuiet (gt : 3 < slot.arity) {rows : List Key} (wanted : List Key) (sub : wanted ⊆ rows)
    (off : Procedure slot Δ (fires (menu q p rows) u).neg) :
    Procedure slot Δ (noNumbers q u wanted) := by
  match wanted with
  | [] => exact .small gt (.refl _)
  | a :: as =>
    exact join gt (silentAt gt rows (sub (List.mem_cons_self ..)) off)
      (allQuiet gt as (fun _ h => sub (List.mem_cons_of_mem a h)) off)
termination_by structural wanted

def tailOff (gt : 3 < slot.arity) (rows : List Key)
    (off : Procedure slot Δ (fires (menu q p rows) u).neg) :
    Procedure slot Δ (fires p u).neg := by
  match rows with
  | [] => exact off
  | a :: as =>
    exact tailOff gt as (eitherOff (p := test q a) (t := menu q p as) gt off).conjRight
termination_by structural rows

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
