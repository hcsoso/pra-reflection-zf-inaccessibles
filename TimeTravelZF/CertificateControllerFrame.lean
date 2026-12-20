
import TimeTravelZF.CertificateBranchBounds

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open TreeScan.Travel.Inputs.Archive.Links.Cert (pointer)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill (allowed)

def receiverOK (k : Nat) :=
  allowed k (pointer (Full.decodeAll (Term.var (n := 29))).receiverTree)

def dispatchFormula (k : Nat) :=
  Full.dispatchRows k (Full.contextAt Term.var) (.var 27) (Full.decodeAll (Term.var (n := 29))) (.var 17) (.var 18)

def dispatchLaw (k : Nat) := Formula.imp (moving k) (.imp (checks k) (.imp (receiverOK k) (dispatchFormula k)))


open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate

def receiverAddress := address (Full.decodeAll (Term.var (n := 29))).receiverTree

def fallbackAt (k : Nat) := Formula.imp (.eq (.unary Restart.Cutoff.Guarded.Mode.flag receiverAddress) .zero)
  (prior (legacyGate Restart.Cutoff.Guarded.Mode.baseline k) receiverAddress)

def receiverLaw (k : Nat) :=
  Formula.imp (moving k) (.imp (checks k) (.imp (pages k) (.imp (fallbackAt k) (receiverOK k))))

def headPattern (k : Nat) : Fin 29 → Term 2 :=
  Layout.fields k .zero .zero (.var 0) (.var 1) .zero

def switchWidth (k : Nat) := max (Slot.peak Restart.Cutoff.Guarded.Mode.flag + 1)
  (Slot.peak (legacyGate Restart.Cutoff.Guarded.Mode.baseline k) + 1)

def headerWidth (k : Nat) := max (Slot.maximum (fun i => Slot.termPeak (headPattern k i)) + 1)
  (switchWidth k)

open Restart.Cutoff.Guarded.Dynamic.Session (pairLaw)

open Restart.Cutoff.Guarded.Geometry (seedSchema stepSchema)
open Restart.Cutoff.Guarded.TagRun (schema)

def retentionWidth (k : Nat) :=
  max (formulaPeak (schema k) + 1)
    (max (formulaPeak (seedSchema k) + 1) (formulaPeak (stepSchema k) + 1))

open Restart.Cutoff.Guarded.TagRun (sameLaw)
open Restart.Cutoff.Guarded.Dynamic.Session (replyLaw)
open Restart.Cutoff.Guarded.Dynamic.Landing renaming law → tripLaw

def tripWidth (k : Nat) :=
  max (formulaPeak (tripLaw k Term.var) + 1)
    (max (formulaPeak (replyLaw k Term.var) + 1) (formulaPeak (sameLaw k Term.var) + 1))

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry (itemLaw siteLaw)

def branchWidth (k : Nat) :=
  max (formulaPeak (itemLaw k Term.var) + 1) (formulaPeak (siteLaw k Term.var) + 1)

def frameWidth (k : Nat) :=
  max (max (max (Ports.controllerWidth k) (formulaPeak (pairLaw k Term.var) + 1)) (max (retentionWidth k) (max (tripWidth k) (branchWidth k)))) (max creditWidth
    (max (formulaPeak (ready k) + 1) (max (formulaPeak (grade k) + 1) (max (formulaPeak (moving k) + 1) (max (formulaPeak (physical k) + 1) (max (formulaPeak (pages k) + 1) (max (formulaPeak (checks k) + 1) (max (headerWidth k) (max (formulaPeak (dispatchLaw k) + 1) (formulaPeak (receiverLaw k) + 1))))))))))

def frame := (z.bind k P).slots k (frameWidth k)

theorem frameController : Ports.controllerWidth k ≤ frameWidth k :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

theorem framePair : formulaPeak (pairLaw k Term.var) < frameWidth k :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

theorem frameRetention : retentionWidth k ≤ frameWidth k :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem frameBranchBounds : max (tripWidth k) (branchWidth k) ≤ frameWidth k :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem frameTrip : tripWidth k ≤ frameWidth k :=
  Nat.le_trans (Nat.le_max_left _ _) (frameBranchBounds k)

theorem frameBranch : branchWidth k ≤ frameWidth k :=
  Nat.le_trans (Nat.le_max_right _ _) (frameBranchBounds k)

theorem frameCredit : creditWidth ≤ frameWidth k :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem frameSize : frameWidth k ≤ (z.frame k P).arity := Nat.le_max_right _ _

def frameFact (A : Formula 29) := (z.retained k).Fact k
  ((z.frame k P).form (Layout.slotsFor k z.input) A)

def staticFact {A : Formula 29} (h : formulaPeak A + 1 ≤ frameWidth k)
    (r : (z.retained k).Fact k ((z.retained k).localForm k A)) : z.frameFact k P A :=
  Template.Row.cast r ((z.frame k P).staticForm (Layout.slotsFor k z.input) A
    (Nat.le_trans h (z.frameSize k P)))

def frameReady : z.frameFact k P (ready k) :=
  z.staticFact k P (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.retained k).readyProof k)

def frameGrade : z.frameFact k P (grade k) :=
  z.staticFact k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.retained k).gradeProof k)

def frameMoving : z.frameFact k P (moving k) :=
  z.staticFact k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.retained k).movingProof k)

def framePhysical : z.frameFact k P (physical k) :=
  z.staticFact k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.retained k).physicalProof k)

def framePages : z.frameFact k P (pages k) :=
  z.staticFact k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.retained k).pagesProof k)

def frameChecks : z.frameFact k P (checks k) :=
  z.staticFact k P (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
    ((z.retained k).checksProof k)

def frameSites : z.frameFact k P (oldSites ((z.bind k P).siteChannel k (frameWidth k)) (.var 10)) :=
  z.compiledSites k (frameWidth k) P (Nat.le_trans (fitsController k) (frameController k))

def frameSolvency : z.frameFact k P (solvent ((z.bind k P).ordinaryChannel k (frameWidth k)) (.var 10)) :=
  z.compiledCredit k P (frameWidth k) (frameCredit k)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields