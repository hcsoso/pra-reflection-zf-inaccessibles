import TimeTravelZF.CertificateSessionHistoryStartCandidate
import TimeTravelZF.CertificateSessionHistoryStartEvalApply

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 420000
set_option pp.maxSteps 120

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open ScanTable.Bridge (NodeFits LaunchFits sameNot threeEq)

open ScanTable.Bridge (source DirectFits sourceEq)
open ScanTable.FixedLookup (noSets directSets)
open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth)
open ScanTable.FixedBook (full)

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

open ScanTable.FixedLookup (numbersLaw finalSites remainingLaw reduceNumbers)

open ScanTable.FixedLookup (keysOf)
open ScanTable.FixedLookup.NumberGate (replyLaw fromReply)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)

open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth sitesWidth Handler removeSites resolved)

open ScanTable.FixedLookup renaming result → remainderHit
open Inaccessible.Induction.Transfer
open ScanTable.FixedLookup (outerMiss)
open ScanTable.FixedLookup.NumberGate (off)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt)

open ScanTable.FixedLookup.NumberGate (Part menu)
open ScanTable.FixedLookup.NumberGate.LiteralPass (exclude)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu renaming gate → menuUnary


namespace Launch
variable {t : Slot 2} {Γ : List (Formula m)}

variable {L : HistoryInduction.Language} {U V : Slot 2}

open Uniform.Fields.LaunchLog (frameAt baseAt stackAt journalAt active chosen)

open Pattern (eval)
open Pattern.Standard (sat add sound)
open Uniform.Fields.LaunchLog (reads)
variable {ρ : Fin 2 → Nat}

def throughMenu (q : Program 3) (u : Term m) (A : Formula m)
    (positive : Procedure t [] (launchLaw q u A.neg)) :
    Procedure t [] (.imp A (launchLaw q u .falsum)) := by
  refine .impElim (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))) positive
  let Δ := [remainingThree q u,truthAt u,noSets u,source q u,A,launchLaw q u A.neg]
  have rule : Procedure t Δ (launchLaw q u A.neg) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  exact ((((rule.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim
    (.logical (.premise (.succ (.succ .zero))))).impElim
    (.logical (.premise (.succ .zero)))).impElim (.logical (.premise .zero))).impElim
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))

theorem renderAt (d : Nat) (rooms : ∀ V : Slot 2, V.arity = d → VariableRoom m V)
    (τ : Slots 2 (m+2)) (q : Program 3) (s : Term 2)
    (fit : VariableRoom m t) (small : peak q < t.arity) (value : eval ρ s = program q) :
    eval ρ (t.form τ (launchLaw q (.var 0) .falsum)) =
      eval ρ ((symbols s).statement (kit m d rooms) τ) := by
  let K := kit m d rooms
  let C := symbols s
  let U := C.view K
  let p := C.head K
  let X := Formula.eq (t.code q) (U.code p)
  have Xok : sat ρ [X] := by
    refine add (fun _ h => nomatch h) ?_
    change eval ρ (t.code q) = eval ρ (U.code p)
    have fixed := Pattern.Standard.closed (t.unaffected q small) ρ
    rw [← fixed, Pattern.numeralEval]
    unfold U p Symbols.head
    rw [Slot.replaceMarker]
    exact (RootCode.guardThreeEval ρ value).symm
  have cap : VariableRoom m U := rooms U rfl
  have law := transport (U := t) (V := U) (Δ := [X]) τ fit cap (p := q) (q := p) (A := .falsum) (B := .falsum)
    (.logical (.premise .zero)) (.refl Assembly.bottom)
  exact sound law ρ Xok

theorem proposed {g major minor : Term 2}
    (τ : Slots 2 (m+2)) (q : Program 3) (s code : Term 2)
    (fit : VariableRoom m t) (small : peak q < t.arity) (value : eval ρ s = program q)
    (A : Formula (m+2))
    (top : reads ρ L w g (t.form τ (.imp A (launchLaw q (.var 0) .falsum))) major)
    (bot : reads ρ L w g (t.form τ A) minor)
    (assembled : eval ρ code = eval ρ (Scan.MP.code (t.form τ A) major minor)) :
    let h := (symbols s).offer (combined m) L τ w g code
    eval ρ h.observed = eval ρ h.expected := by
  let h := (symbols s).offer (combined m) L τ w g code
  have used : reads ρ L w g (t.form τ (launchLaw q (.var 0) .falsum))
      (Scan.MP.code (t.form τ A) major minor) := reads.apply top bot
  exact reads.accepts h used assembled (renderAt (variableCapacity m).width (readerRoom m) τ q s fit small value)

end Launch

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
