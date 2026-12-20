import TimeTravelZF.CertificateModeLegacy

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000


open Inaccessible.Induction.Transfer.Funded (Model)
open Travel.Agreement Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
open Annotation (counter)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → serviceMode, small → smallMode
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming checkEq → checkPrior, inspect → inspectPrior
namespace Mode
variable {t q₀ : Term n} {q : Program 1}

def inspectCongr {p : Program 1}
    (e : Proof Δ (.eq (.unary q (Links.target t r)) (.unary p (Links.target t r)))) :
    Proof Δ (.eq (.binary (inspectPrior q) (Links.target t r) .zero)
      (.binary (inspectPrior p) (Links.target t r) .zero)) := by
  have read (u : Program 1) := checkPrior (Δ := Δ) u (Links.number r) (sourceF r) (Annotation.origin t)
    (Annotation.pivot t) (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
    (Links.context r) (Annotation.deps t) (Links.notes r) (children r)
  exact (read q).eqTrans ((mapThree .ifZero (.refl _)
    (mapThree .ifZero (.refl _) (.refl _) e) (.refl _)).eqTrans (read p).symmEq)

def addressAgreement (M : Model) (k : Nat) (c : Term n) :
    Proof Δ (.eq (.binary (inspectPrior (choose k (legacyGate M k))) (address c) .zero)
      (.binary (inspectPrior (legacyGate M k)) (address c) .zero)) :=
  inspectCongr (chooseTarget M k _ _)

def forward (M : Model) (k : Nat) (c : Term n)
    (p : Proof Δ (prior (legacyGate M k) (address c))) :
    Proof Δ (prior (choose k (legacyGate M k)) (address c)) :=
  (addressAgreement M k c).eqTrans p

def backward (M : Model) (k : Nat) (c : Term n)
    (p : Proof Δ (prior (choose k (legacyGate M k)) (address c))) :
    Proof Δ (prior (legacyGate M k) (address c)) :=
  (addressAgreement M k c).symmEq.eqTrans p

end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
