import TimeTravelZF.CertificateScanTableGateRule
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

def restoreOrdinary (gt : 3 < slot.arity) (paths : covered p)
    (es : List Index.Key) (sub : es ⊆ lastSites) (cap : neededWidth es < slot.arity)
    (miss : Procedure slot Δ (off p u)) (restOff : Procedure slot Δ (absent u (arithmeticOnly es))) :
    Procedure slot Δ (absent u es) := by
  match es with
  | [] => exact .small gt (.refl _)
  | e :: es =>
    have sub' : es ⊆ lastSites := fun _ h => sub (List.mem_cons_of_mem e h)
    have tailCap := Nat.lt_of_le_of_lt (Nat.le_max_right (cost e) (neededWidth es)) cap
    cases eq : testOf (target e) with
    | none =>
      simp only [arithmeticOnly,List.filter_cons,eq,Option.isNone_none,ite_true,absent] at restOff
      exact join gt restOff.conjLeft (restoreOrdinary gt paths es sub' tailCap miss restOff.conjRight)
    | some t =>
      simp only [arithmeticOnly,List.filter_cons,eq,Option.isNone_some,Bool.false_eq_true,ite_false] at restOff
      have mem := sub (List.mem_cons_self ..)
      have small := Nat.lt_of_le_of_lt (Nat.le_max_left (cost e) (neededWidth es)) cap
      have hit := (gateRule mem eq small u).impElim ((paths mem eq).subgate gt miss)
      exact join gt hit (restoreOrdinary gt paths es sub' tailCap miss restOff)
termination_by structural es

def reduced (r b : Program 3) (p : Program 2) (rows : List Key) (u : Term n) :=
  Formula.imp (off (NumberGate.menu (full r b) p rows) u)
    (.conj (off p u) (.imp (others (full r b) u) (.imp (outerMiss r b u)
      (.imp (absent u (arithmeticOnly lastSites)) (result r u)))))

def eliminateRows (gt : 3 < slot.arity) (paths : covered p)
    (cap : neededWidth lastSites < slot.arity)
    (r b : Program 3) (rows : List Key) (u : Term n) :
    Procedure slot Δ (.imp (replyLaw r b p rows u) (reduced r b p rows u)) := by
  refine .impIntro (.impIntro (join gt ?_ ?_))
  · exact .conjLeft (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
  · refine .impIntro (.impIntro (.impIntro ?_))
    have h : Procedure slot
        (absent u (arithmeticOnly lastSites) :: outerMiss r b u :: others (full r b) u ::
          off (NumberGate.menu (full r b) p rows) u :: replyLaw r b p rows u :: Δ)
        (.conj (off p u) (.imp (others (full r b) u) (.imp (outerMiss r b u)
          (.imp (absent u lastSites) (result r u))))) :=
      .impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
        (.logical (.premise (.succ (.succ (.succ .zero)))))
    exact .impElim (.impElim (.impElim h.conjRight (.logical (.premise (.succ (.succ .zero)))))
      (.logical (.premise (.succ .zero))))
      (restoreOrdinary gt paths lastSites (fun _ m => m) cap h.conjLeft (.logical (.premise .zero)))

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
