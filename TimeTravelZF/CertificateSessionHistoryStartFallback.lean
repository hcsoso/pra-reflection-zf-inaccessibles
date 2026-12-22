import TimeTravelZF.CertificateSessionHistoryStartMenu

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
set_option maxHeartbeats 500000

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

def zeroDisabled (gt : 3 < t.arity) (q : Program 3) (x g : Term m) :
    Procedure t Γ (TreeScan.enabled (.zero 3) q x g).neg := by
  let A := TreeScan.enabled (.zero 3) q x g
  have hit : ArithmeticRow (A :: Γ) A := .logical (.premise .zero)
  refine .small gt (.impIntro (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ ?_))
  exact .eqTrans hit.conjRight.symmEq ⟨.equation (.zero _),fun _ _ => trivial⟩

def fallback := full (.zero 3) (.zero 3)
def fallbackGate (p : Program 2) := menuUnary (menu fallback p (keysOf finalSites))

/-- The reader with two zero rules still answers structural, set, numerical
    and terminal requests. Only the two variable rules disappear. -/
def fallbackLaw (fit : VariableRoom m t) (p : Program 2) (paths : Handler p)
    (succ : Part (Literal.gateCode Literal.successorBody) p) (u : Term (m+2)) :
    Procedure t [] (launchLaw fallback u (noGate (fallbackGate p) u).neg) := by
  let E := endCases (.zero 3) (.zero 3) p (keysOf finalSites) u
  have gt := fit.lookup.book.room.scan.wide
  have base := endRule fit (.zero 3) (.zero 3) p (keysOf finalSites) (fun _ h => h) paths u
  refine .impElim (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))) base
  have h : Procedure t (noGate (fallbackGate p) u :: remainingThree fallback u :: truthAt u ::
      noSets u :: source fallback u :: launchLaw fallback u E :: []) E :=
    ((((Procedure.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))).impElim
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))).impElim
      (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim
      (.logical (.premise (.succ (.succ .zero))))).impElim (.logical (.premise (.succ .zero)))
  have fire := h.impElim (.logical (.premise .zero))
  have rest := fire.impElim (.impIntro (exclude gt succ fallback (.logical (.premise .zero))))
  exact (rest.impElim (.impIntro (zeroDisabled gt _ _ _))).impElim (.impIntro (zeroDisabled gt _ _ _))

end Launch


end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
