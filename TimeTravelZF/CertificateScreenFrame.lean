
import TimeTravelZF.CertificateSessionContractTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin rebuilt)
open Template (HistoryRow Row)

def screenFact (A : Formula 29) := (z.screenedJournal k P).Fact k
  ((z.frame k P).form (Layout.slotsFor k z.input) A)

def screenStatic {A : Formula 29} (h : formulaPeak A + 1 ≤ frameWidth k)
    (r : (z.screenedJournal k P).Fact k ((z.screenedJournal k P).localForm k A)) : z.screenFact k P A :=
  Template.Row.cast r ((z.frame k P).staticForm (Layout.slotsFor k z.input) A
    (Nat.le_trans h (z.frameSize k P)))

def screenReady : z.screenFact k P (ready k) :=
  z.screenStatic k P (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.screenedJournal k P).readyProof k)

def screenGrade : z.screenFact k P (grade k) :=
  z.screenStatic k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.screenedJournal k P).gradeProof k)

def screenMoving : z.screenFact k P (moving k) :=
  z.screenStatic k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.screenedJournal k P).movingProof k)

def screenPhysical : z.screenFact k P (physical k) :=
  z.screenStatic k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.screenedJournal k P).physicalProof k)

def screenPages : z.screenFact k P (pages k) :=
  z.screenStatic k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.screenedJournal k P).pagesProof k)

def screenChecks : z.screenFact k P (checks k) :=
  z.screenStatic k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.screenedJournal k P).checksProof k)


def screenConclusion (A : Formula 29) :=
  let w := z.withJournal k P
  HistoryRow (Inaccessible.Induction.language k) hypotheses (FamilyCode.inner width)
    (((w.screenedJournal k P).opened k).tail 0) ((z.frame k P).form (Layout.slotsFor k z.input) A)

def screenSource (ok : (z.frame k P).Good hypotheses) :
    (z.withJournal k P).screenFact k P (z.sourceFormula k P) :=
  ((z.withJournal k P).originalProof k (z.screenCode k P)).cast
    (RootCode.yes _ _ (z.journalValid k P ok))

def screenPair {A B : Formula 29}
    (a : (z.withJournal k P.guarded).screenFact k P.guarded A)
    (b : (z.withJournal k P.guarded).screenFact k P.guarded B) :
    z.screenConclusion k P.guarded (.conj A B) := by
  let w := z.withJournal k P.guarded
  let L := Inaccessible.Induction.language k
  have gt := ((z.bind k P.guarded).room k (frameWidth k)).wide
  have law : Procedure (z.frame k P.guarded) [] (.imp A (.imp B (.conj A B))) :=
    .impIntro (.impIntro (join gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have r := law.run (z.guardedFrame k P) (Template.Root.fields k width z.symbol)
    ((w.screenedJournal k P.guarded).opened k)
  exact HistoryRow.apply (HistoryRow.apply (Row.history r L) (Row.history a L)) (Row.history b L)

def screenHeader {A : Formula 29} (r : z.screenConclusion k P A) :
    z.screenConclusion k P (A.subst (z.inputHeader k P)) := by
  let σ := Layout.slotsFor k z.input
  let S := z.frame k P
  have e := sameForm S σ (S.plug σ (z.inputHeader k P)) (z.headAgreement k P) A
  rw [S.plugForm] at e
  exact HistoryRow.cast r e

def screenPrepared : z.screenConclusion k P.guarded (prepared k (z.cost k P.guarded)) := by
  let w := z.withJournal k P.guarded
  rw [← subPrepared]
  exact z.screenHeader k P.guarded (z.screenPair k P
    (w.screenReady k P.guarded) (w.screenPhysical k P.guarded))

def screenCargo :
    z.screenConclusion k P.guarded (sourceCargo k (z.cost k P.guarded) (z.scanAt k P.guarded)) := by
  let w := z.withJournal k P.guarded
  rw [← subCargo]
  exact z.screenHeader k P.guarded (z.screenPair k P
    (z.screenSource k P.guarded (z.guardedFrame k P)) (w.screenPages k P.guarded))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields