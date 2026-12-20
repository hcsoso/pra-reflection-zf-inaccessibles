import TimeTravelZF.CertificateFrameJournal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open Template (HistoryRow Row)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports) {A : Formula 29}

def requirements (A : Formula 29) :=
  let Q := z.bind k P
  let d := frameWidth k
  Formula.imp (ready k) (.imp (grade k) (.imp (moving k)
    (.imp (physical k) (.imp (pages k) (.imp (checks k)
    (.imp (solvent (Q.ordinaryChannel k d) (.var 10))
    (.imp (oldSites (Q.siteChannel k d) (.var 10)) (.imp (z.sourceFormula k P) A))))))))

def conclusionAt (A : Formula 29) :=
  let w := z.withJournal k P
  HistoryRow (Inaccessible.Induction.language k) hypotheses (FamilyCode.inner width)
    (((w.retained k).opened k).tail 0) ((z.frame k P).form (Layout.slotsFor k z.input) A)

/-- The symbolic file and eight other facts are supplied from the opened
record. The client only specifies its deduction on the 29 input slots. -/
def useFrame (ok : (z.frame k P).Good hypotheses)
    (p : Procedure (z.frame k P) [] (z.requirements k P A)) :
    z.conclusionAt k P A := by
  let w := z.withJournal k P
  let L := Inaccessible.Induction.language k
  have row := p.run ok (Template.Root.fields k width z.symbol) ((w.retained k).opened k)
  have r0 := Row.history row L
  have r1 := HistoryRow.apply r0 (Row.history (w.frameReady k P) L)
  have r2 := HistoryRow.apply r1 (Row.history (w.frameGrade k P) L)
  have r3 := HistoryRow.apply r2 (Row.history (w.frameMoving k P) L)
  have r4 := HistoryRow.apply r3 (Row.history (w.framePhysical k P) L)
  have r5 := HistoryRow.apply r4 (Row.history (w.framePages k P) L)
  have r6 := HistoryRow.apply r5 (Row.history (w.frameChecks k P) L)
  have r7 := HistoryRow.apply r6 (Row.history (w.frameSolvency k P) L)
  have r8 := HistoryRow.apply r7 (Row.history (w.frameSites k P) L)
  have r9 := HistoryRow.apply r8 (Row.history (z.frameJournal k P ok) L)
  exact r9

def useGuarded (p : Procedure (z.frame k P.guarded) [] (z.requirements k P.guarded A)) :
    z.conclusionAt k P.guarded A :=
  z.useFrame k P.guarded (z.guardedFrame k P) p

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
