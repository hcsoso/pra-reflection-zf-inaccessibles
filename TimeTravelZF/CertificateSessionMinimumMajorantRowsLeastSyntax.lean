import TimeTravelZF.CertificateSessionMinimumMajorantRowsStep
import TimeTravelZF.CertificateSessionMinimumMajorantRowsPair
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

open Inaccessible.Induction.Transfer
open Arithmetic.Certificate
open Source.Quote (form)
open TreeScan.Library.Encode (val)

theorem syntaxByTerm {u : Aux.F → Aux.F} {t : Term 1}
    (h : ∀ A, Pattern.eval (Descend.single (formulaCode A)) t = formulaCode (u A)) :
    Lift.Syntax u := by
  obtain ⟨f,hf⟩ := majorize (Test.term t)
  refine ⟨f,fun A => ?_⟩
  change formulaCode (u A) ≤ _
  rw [← h]
  exact hf _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem syntaxRest : Lift.Syntax (fun A => A.substN (Aux.under Aux.nextVar)) :=
  syntaxByTerm (t := BinderCode.raiseN (.var 0)) (fun A => BinderCode.raiseNEq (C := A) (x := .var 0) rfl)

theorem syntaxGoal : Lift.Syntax Aux.leastNumber :=
  syntaxByTerm GateCode.leastEq

theorem syntaxBody : Lift.Syntax (fun A => .conj A (.neg (Aux.Replay.Least.smaller A))) :=
  syntaxGoal.congr (fun _ => Nat.le_of_lt Arithmetic.Certificate.Majorant.right)

theorem syntaxLifted : Lift.Syntax (fun A => (Aux.leastNumber A).liftN) :=
  syntaxByTerm GateCode.receiverBody

theorem questionPair (n : Nat) : Equal (fun A => val (n := n) (form (Minimum.lowerBody A)))
    (fun A => joinCode 9 (val (form (.lt (.var 0) (.var 1)))) (Minimum.rest A)) :=
  pairBound (u := fun _ => .lt (.var 0) (.var 1)) (.constant _) syntaxRest

theorem quotePair (n : Nat) : Equal (fun A => val (n := n) (form (.conj A (.neg (Aux.Replay.Least.smaller A)))))
    (fun A => joinCode 9 (val (form A)) (Exit.neg (Minimum.question A))) :=
  (readTag 9 (Reads.binary .pairCode (readVal (n := n) (u := form)
    (codePrice (u := id) ⟨.same,fun _ => Nat.le_refl _⟩))
    (readTag 8 (readTag 11 (readVal (codePrice (u := Minimum.lowerBody)
      (syntaxByTerm (t := GateCode.lower (.var 0)) (fun A => GateCode.lowerEq A (x := .var 0) rfl)))))))).out

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
