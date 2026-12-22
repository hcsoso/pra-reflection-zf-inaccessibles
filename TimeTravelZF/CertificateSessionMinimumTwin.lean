import TimeTravelZF.CertificateSessionMinimumJointScanner
import TimeTravelZF.CertificateSessionSeedChecked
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

open Uniform.Fields.LaunchLog (frameAt stackAt seedBase seedStack journalAt active chosen)

def returnChecked (z : Uniform.Fields) (P : Ports) (σ : Slots 2 m) (B : Formula m) (x y r : Term m)
    (s₀ : Term 2) (T : Symbols)
    (ok : (frameAt z D.k P s₀).Good Uniform.hypotheses)
    (v : Admissible Uniform.hypotheses σ (FamilyCode.inner Uniform.width))
    (room : Session.SessionRoom D.k (frameAt z D.k P s₀))
    (cap : StallRoom D.k m (frameAt z D.k P s₀))
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (e : let s := s₀
         Proof Uniform.hypotheses (.eq ((frameAt z D.k P s).code D.scanner) (RootCode.guardThree T.scan)))
    (row :
      let τ := extend (extend σ)
      HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses
        Uniform.Fields.LaunchLog.launchWidth
        (stackAt z D.k P τ (stalled D B x y r) s₀)
        (T.statement (combined m) τ)) :
    let s := s₀
    let S := frameAt z D.k P s
    let G := (journalAt z D.k P s).opened D.k
    let H := S.trialScope D ok v G B x y r
    HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses Uniform.Fields.LaunchLog.launchWidth
      (cons (S.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (S.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  let K := combined m
  let τ := extend (extend σ)
  let Γ := stalled D B x y r
  let s := s₀
  let S := frameAt z D.k P s
  let G := (journalAt z D.k P s).opened D.k
  let U := T.view K
  let q := T.head K
  have eq : Proof Uniform.hypotheses (.eq (S.code D.scanner) (U.code q)) := by
    unfold q U Symbols.head
    rw [Slot.replaceMarker]
    exact e
  have fit : VariableRoom m U := readerRoom m U (Eq.refl (variableCapacity m).width)
  have use := S.stallRead D room cap gate ok v G B x y r U (T.good K) fit.reader q eq
    (evaluation q (.var 0) .falsum)
  change HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses Uniform.Fields.LaunchLog.launchWidth
    (S.language.stack (extend (extend σ)) (G.up.up.tail 0) Γ)
    (U.form τ (launchLaw q (.var 0) .falsum)) at row
  rw [← S.stackEq ok v.up.up G.up.up Γ] at row
  exact S.launchAfterStall D ok v G B x y r (HistoryRow.apply use row)


open Uniform.Fields.LaunchLog (commonFlag guardedScan simultaneous)

variable (z : Uniform.Fields) (P : Ports)
variable (ν τ : Slots 2 m) (B A : Formula m) (x y r i j : Term m)
variable (c : Symbols) (rc sc : Term 2)

def twinFlag := commonFlag z D.k P c (combined m) (combined m)
  (extend (extend ν)) (stalled D B x y r) rc (extend (extend τ)) (seedStalled D A i j) sc

def twinScanner := guardedScan c (combined m) (twinFlag D z P ν τ B A x y r i j c rc sc)

local notation "selectedScan" => (twinScanner D z P ν τ B A x y r i j c rc sc)

def twinChecked
    (ok : (frameAt z D.k P selectedScan).Good Uniform.hypotheses)
    (v : Admissible Uniform.hypotheses ν (FamilyCode.inner Uniform.width))
    (a : Admissible Uniform.hypotheses τ Uniform.width)
    (room : Session.SessionRoom D.k (frameAt z D.k P selectedScan))
    (cap : StallRoom D.k m (frameAt z D.k P selectedScan))
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (e : Proof Uniform.hypotheses (.eq ((frameAt z D.k P selectedScan).code D.scanner) selectedScan)) :
    let s := selectedScan
    let S := frameAt z D.k P s
    let GR := (journalAt z D.k P s).opened D.k
    let H := S.trialScope D ok v GR B x y r
    let HR := HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses Uniform.Fields.LaunchLog.launchWidth
      (cons (S.form (extend (extend ν)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (S.form (extend (extend ν)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)
    let G := (journalAt z D.k P s).launching D.k
    let H₀ := S.seedScope D ok a G A i
    HR × HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses
      Uniform.Fields.LaunchLog.firstWidth
      (cons (S.form (extend (extend τ)) (Register.last (occurrences D (rise i) (rise j))))
        (H₀.up.tail 0))
      (S.form (extend (extend τ)) (lateIdle D (rise (rise i)) (rise (rise j)) (.var 0)).neg) := by
  let rows := simultaneous z D.k P c (combined m) (combined m)
    (extend (extend ν)) (stalled D B x y r) rc (extend (extend τ)) (seedStalled D A i j) sc
    rfl rfl rfl v.up.up a.up.up ok
  let T := c.select (combined m) (twinFlag D z P ν τ B A x y r i j c rc sc)
  exact ⟨returnChecked D z P ν B x y r selectedScan T ok v room cap gate e rows.1,
    seedChecked D z P τ A i j selectedScan T ok a room cap gate e rows.2⟩

end Launch
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
