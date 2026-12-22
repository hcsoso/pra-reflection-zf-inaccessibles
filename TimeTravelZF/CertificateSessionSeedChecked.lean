import TimeTravelZF.CertificateSessionSeedStack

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

open Uniform.Fields.LaunchLog (frameAt seedBase seedStack journalAt active chosen)

def seedChecked (z : Uniform.Fields) (P : Ports) (σ : Slots 2 m) (B : Formula m) (x y : Term m)
    (s₀ : Term 2) (T : Symbols)
    (ok : (frameAt z D.k P s₀).Good Uniform.hypotheses)
    (v : Admissible Uniform.hypotheses σ Uniform.width)
    (room : Session.SessionRoom D.k (frameAt z D.k P s₀))
    (cap : StallRoom D.k m (frameAt z D.k P s₀))
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (e : let s := s₀
         Proof Uniform.hypotheses (.eq ((frameAt z D.k P s).code D.scanner) (RootCode.guardThree T.scan)))
    (row :
      let τ := extend (extend σ)
      HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses
        (.unary .succ (.unary .succ Uniform.width))
        (seedStack z D.k P τ (seedStalled D B x y) s₀)
        (T.statement (combined m) τ)) :
    let s := s₀
    let S := frameAt z D.k P s
    let G := (journalAt z D.k P s).launching D.k
    let H := S.seedScope D ok v G B x
    HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses (.unary .succ (.unary .succ Uniform.width))
      (cons (S.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (S.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  let K := combined m
  let τ := extend (extend σ)
  let Γ := seedStalled D B x y
  let s := s₀
  let S := frameAt z D.k P s
  let G := (journalAt z D.k P s).launching D.k
  let U := T.view K
  let q := T.head K
  have eq : Proof Uniform.hypotheses (.eq (S.code D.scanner) (U.code q)) := by
    unfold q U Symbols.head
    rw [Slot.replaceMarker]
    exact e
  have fit : VariableRoom m U := readerRoom m U (Eq.refl (variableCapacity m).width)
  have use := S.seedStallRead D room cap gate ok v G B x y U (T.good K) fit.reader q eq
    (evaluation q (.var 0) .falsum)
  change HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses (.unary .succ (.unary .succ Uniform.width))
    (S.language.stack (extend (extend σ)) (G.up.up.tail 0) Γ)
    (U.form τ (launchLaw q (.var 0) .falsum)) at row
  rw [← S.stackEq ok v.up.up G.up.up Γ] at row
  exact S.seedAfterStall D ok v G B x y (HistoryRow.apply use row)

end Launch

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
