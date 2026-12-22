import TimeTravelZF.CertificateSessionHistoryStartFallback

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

variable {L : HistoryInduction.Language} {U V : Slot 2}

def claim (q : Program 3) (f : Program 1) (u : Term m) :=
  launchLaw q u (noGate f u).neg

def transport (τ : Slots 2 (m+2)) (a : VariableRoom m U) (b : VariableRoom m V)
    {p q : Program 3} {A B : Formula (m+2)} (scan : Proof Δ (.eq (U.code p) (V.code q)))
    (goal : Proof Δ (.eq (U.form τ A) (V.form τ B))) :
    Proof Δ (.eq (U.form τ (launchLaw p (.var 0) A)) (V.form τ (launchLaw q (.var 0) B))) := by
  let u := Term.var (n := m+2) 0
  have sourceMatch := sourceEq τ u a.reader.node b.reader.node scan
  have setMatch := (U.staticForm (Δ := Δ) τ (noSets u) a.reader.sets).symmEq.eqTrans
    (V.staticForm τ (noSets u) b.reader.sets)
  have truthMatch := (U.staticForm (Δ := Δ) τ (truthAt u) a.reader.truth).symmEq.eqTrans
    (V.staticForm τ (truthAt u) b.reader.truth)
  have direct := threeEq τ u a.reader.node.tests b.reader.node.tests a.reader.peaks b.reader.peaks scan
  exact Template.pairMove 3 sourceMatch (Template.pairMove 3 setMatch
    (Template.pairMove 3 truthMatch (Template.pairMove 3 direct goal)))

def congruence (τ : Slots 2 (m+2)) (a : VariableRoom m U) (b : VariableRoom m V)
    {p q : Program 3} {f g : Program 1}
    (scan : Proof Δ (.eq (U.code p) (V.code q))) (gate : Proof Δ (.eq (U.code f) (V.code g))) :
    Proof Δ (.eq (U.form τ (claim p f (.var 0))) (V.form τ (claim q g (.var 0)))) := by
  have key := U.sameGate V a.lookup.book.room.scan.wide b.lookup.book.room.scan.wide τ gate
  exact transport τ a b scan (sameNot τ key)

def evaluation (q : Program 3) (u : Term m) (A : Formula m) :
    Procedure t [] (launchLaw q u (.imp (launchLaw q u A) A)) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact .impElim (.impElim (.impElim (.impElim (.logical (.premise .zero))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero)))

/-- A scanner certificate is checked against all four facts in its actual
    ambient context. The physical menu is read separately. -/
def activate (room : Session.SessionRoom D.k slot) (cap : StallRoom D.k m slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (fit : VariableRoom m t) (q : Program 3) (f : Program 1)
    (e : Proof Δ (.eq (slot.code D.scanner) (t.code q)))
    (candidate : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0)
      (t.form (extend (extend σ)) (claim q f (.var 0))))
    (miss : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0)
      (t.form (extend (extend σ)) (noGate f (.var 0)))) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  let A := (noGate f (.var (n := m+2) 0)).neg
  have use := slot.stallRead D room cap gate ok v G B x y z t good fit.reader q e
    (evaluation q (.var 0) A)
  exact slot.launchAfterStall D ok v G B x y z (HistoryRow.apply (HistoryRow.apply use candidate) miss)

end Launch


end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
