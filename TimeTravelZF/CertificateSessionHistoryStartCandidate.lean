import TimeTravelZF.CertificateSessionHistoryStartShield
import TimeTravelZF.CertificateSessionHistoryStartPrepared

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

theorem readerRoom (m : Nat) (U : Slot 2) (w : U.arity = (variableCapacity m).width) :
    VariableRoom m U :=
  (variableCapacity m).fits U (Nat.le_of_eq w.symm)

def zeroLaw (gt : 3 < t.arity) (u : Term m) :
    Procedure t [] (launchLaw (.zero 3) u .falsum) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  let q := Program.zero 3
  let X := source q u
  have hit : Procedure t [remainingThree q u,truthAt u,noSets u,X] X :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  exact .impElim (zeroDisabled gt q (registerNode u) (registerContext u)) hit.conjRight

/-- A single proof may contain the composition of scanner analysis and
    menu exclusion. A failed check replaces the scanner by the zero rule.
    No accepted proof tree has that root rule. -/
def kit (m d : Nat) (rooms : ∀ t : Slot 2, t.arity = d → VariableRoom m t) : TestPlan (m+2) where
  width := d
  goal := fun q _ => launchLaw q (.var 0) .falsum
  backup := .zero 3
  menu := .zero 1
  same := by
    intro Ξ U V τ a b q r _ _ scan _
    exact transport (m := m) (Δ := Ξ) (U := U) (V := V) (p := q) (q := r) (A := .falsum) (B := .falsum)
      τ (rooms U a) (rooms V b) scan (.refl Assembly.bottom)
  safe := by
    intro U a
    exact zeroLaw (m := m+2) (t := U) (rooms U a).lookup.book.room.scan.wide (.var 0)

def combined (m : Nat) := kit m (variableCapacity m).width (readerRoom m)

def symbols (scan : Term 2) : Symbols := ⟨scan,.zero⟩

def scannerAt (z : Uniform.Fields) (P : Ports) (σ : Slots 2 m) (B : Formula m) (x y r : Term m)
    (scan code : Term 2) :=
  active z D.k P (extend (extend σ)) (stalled D B x y r) (symbols scan) (combined m) code

def proposal (z : Uniform.Fields) (P : Ports) (σ : Slots 2 m) (B : Formula m) (x y r : Term m)
    (scan code : Term 2) :=
  Uniform.Fields.LaunchLog.checkAt z D.k P (extend (extend σ)) (stalled D B x y r)
    (symbols scan) (combined m) code

theorem preserved {ρ : Fin 2 → Nat} {q : Program 3}
    (z : Uniform.Fields) (P : Ports) (σ : Slots 2 m) (B : Formula m) (x y r : Term m)
    (scan code : Term 2) (exactCode : Pattern.eval ρ scan = program q)
    (correct : let h := proposal D z P σ B x y r scan code
               Pattern.eval ρ h.observed = Pattern.eval ρ h.expected) :
    Pattern.eval ρ (scannerAt D z P σ B x y r scan code) = program q := by
  let h := proposal D z P σ B x y r scan code
  let C := symbols scan
  let K := combined m
  have selected : Pattern.eval ρ (C.select K h.test).scan = program q := by
    simp only [Symbols.select,Symbols.head,Slot.replaceMarker]
    exact (RootCode.guarded ρ _ _ (h.accepted correct)).trans (RootCode.guardThreeEval ρ exactCode)
  exact RootCode.guardThreeEval ρ selected

def launchChecked (z : Uniform.Fields) (P : Ports) (σ : Slots 2 m) (B : Formula m) (x y r : Term m)
    (scan code s₀ : Term 2) (choice : s₀ = scannerAt D z P σ B x y r scan code)
    (ok : (frameAt z D.k P s₀).Good Uniform.hypotheses)
    (v : Admissible Uniform.hypotheses σ (FamilyCode.inner Uniform.width))
    (room : Session.SessionRoom D.k (frameAt z D.k P s₀))
    (cap : StallRoom D.k m (frameAt z D.k P s₀))
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (e : let s := s₀
         Proof Uniform.hypotheses (.eq ((frameAt z D.k P s).code D.scanner) s)) :
    let s := s₀
    let S := frameAt z D.k P s
    let G := (journalAt z D.k P s).opened D.k
    let H := S.trialScope D ok v G B x y r
    HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses Uniform.Fields.LaunchLog.launchWidth
      (cons (S.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (S.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  subst s₀
  let K := combined m
  let τ := extend (extend σ)
  let Γ := stalled D B x y r
  let s := scannerAt D z P σ B x y r scan code
  let S := frameAt z D.k P s
  let G := (journalAt z D.k P s).opened D.k
  let T := Uniform.Fields.LaunchLog.chosen z D.k P τ Γ (symbols scan) K code
  let U := T.view K
  let q := T.head K
  have eq : Proof Uniform.hypotheses (.eq (S.code D.scanner) (U.code q)) := by
    unfold q U Symbols.head
    rw [Slot.replaceMarker]
    exact e
  have fit : VariableRoom m U := readerRoom m U (Eq.refl (variableCapacity m).width)
  have use := S.stallRead D room cap gate ok v G B x y r U (T.good K) fit.reader q eq
    (evaluation q (.var 0) .falsum)
  have row := Uniform.Fields.LaunchLog.prepared z D.k P τ Γ (symbols scan) K code v.up.up ok
  change HistoryRow (Inaccessible.Induction.language D.k) Uniform.hypotheses Uniform.Fields.LaunchLog.launchWidth
    (S.language.stack (extend (extend σ)) (G.up.up.tail 0) Γ)
    (U.form τ (launchLaw q (.var 0) .falsum)) at row
  rw [← S.stackEq ok v.up.up G.up.up Γ] at row
  exact S.launchAfterStall D ok v G B x y r (HistoryRow.apply use row)

end Launch

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
