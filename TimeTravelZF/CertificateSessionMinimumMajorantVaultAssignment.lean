import TimeTravelZF.CertificateSessionMinimumMajorantVaultSub
import TimeTravelZF.CertificateSessionMinimumMajorantRowsEntry
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace VaultBound
open MobilePair
open Vault.Lower
open Source.Quote (form)
open Library.Encode (val)
open Minimum (frame argument)
open Minimum.Reply (indexOf)
open Service.Least (rebuilt)
variable {w x y z i j f c u d labels tape log bound : Term n}
open Path.Retain
open Reindex
open Source.Quote (num)
open Annotation (origin)
variable {a lower subBody goal receiver params proofTerm : Term n}
open Vault

open Arithmetic.Certificate (term)
open Arithmetic.Certificate.GateCode (Generates)
open Arithmetic.Certificate
open Service.Least (alignedTree)
attribute [local irreducible] Arithmetic.Certificate.term

def formAt (A : Aux.F) := val (n := 4) (form A)
def lowerAt (A : Aux.F) := formAt (Minimum.lowerBody A)
def goalAt (A : Aux.F) := formAt (.conj A (.neg (.exN (Minimum.lowerBody A))))
def receiveAt (A : Aux.F) := formAt (Aux.leastNumber A).liftN

theorem lowerCode : Priced (fun A => form (Minimum.lowerBody A)) :=
  priceAt (Generates.quoted (x := GateCode.lower (.var 0)) (fun A => GateCode.lowerEq A (x := .var 0) rfl))

theorem lowerEq : Equal lowerAt (fun A => joinCode 9 (val (form (.lt (.var 0) (.var 1))))
    (Minimum.rest A)) := by
  have h : Priced (fun A => form (A.substN (Aux.under Aux.nextVar))) := by
    apply priceAt
    apply Generates.quoted (x := BinderCode.raiseN (.var 0))
    intro A
    exact BinderCode.raiseNEq (x := .var 0) (C := A) rfl
  exact (readTag 9 (Reads.binary .pairCode
    (readVal (n := 4) (u := fun _ => form (.lt (.var 0) (.var 1))) (.constant _))
    (readVal h))).out

theorem goalEq : Equal goalAt (fun A => joinCode 9 (formAt A) (Exit.neg (Minimum.question A))) :=
  (readTag 9 (Reads.binary .pairCode (readVal (n := 4) (u := form)
    (codePrice (u := id) ⟨.same,fun _ => Nat.le_refl _⟩))
    (readTag 8 (readTag 11 (readVal lowerCode))))).out

def assignment (t x c : Term 4) (A : Aux.F) : Fin 11 → Term 4 :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2) (Fin.cases (.var 3)
    (Fin.cases (formAt A) (Fin.cases (lowerAt A) (Fin.cases (Minimum.rest A)
      (Fin.cases (goalAt A) (Fin.cases (receiveAt A) (Fin.cases (Minimum.parameters A)
        (Fin.cases (Minimum.answer A (Minimum.Reply.base (Annotation.frame t)) x
          (alignedTree A t x c)) Fin.elim0))))))))))

theorem sizeAt (t x c : Term 4) (i : Fin 11) :
    Small (fun A => assignment t x c A i) := by
  have hr : Small receiveAt := Below.generated (Produces.quote (.quoted GateCode.receiverBody))
  have h : Small (fun A => Minimum.answer A (Minimum.Reply.base (Annotation.frame t)) x
      (alignedTree A t x c)) :=
    Below.generated (Produces.rebuild (.fixed _) (.fixed _) (Produces.part (Produces.retained t x c)))
  exact Fin.cases (Below.constant (term (.var (n := 4) 0)))
    (Fin.cases (Below.constant (term (.var (n := 4) 1)))
    (Fin.cases (Below.constant (term (.var (n := 4) 2)))
    (Fin.cases (Below.constant (term (.var (n := 4) 3)))
    (Fin.cases (Below.generated (m := 4) Produces.quoted) (Fin.cases lowerEq.src
    (Fin.cases restSmall (Fin.cases goalEq.src (Fin.cases hr (Fin.cases GateTest.parameters
    (Fin.cases h (fun i => Fin.elim0 i))))))))))) i


end VaultBound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
