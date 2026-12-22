import TimeTravelZF.CertificateSessionMinimumRootScreen
import TimeTravelZF.CertificateSessionMinimumSeedOutcome

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
namespace SeedInput

open Inaccessible Transfer Restart.Cutoff.Guarded
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Parameter.Slot (Ports)

theorem ordinaryEval (k : Nat) (P : Ports) (ρ : Fin 2 → Nat) {q : Program 1}
    (r : eval ρ (P.unary 0) = program q) :
    eval ρ (ordinaryCode k P) = program (Mode.Screen.ordinary k q) :=
  GateCode.selectEq (Pattern.numeralEval _ _) (RootCode.gateEval ρ r) (Pattern.numeralEval _ _)

theorem admittedEval (z : Fields) (m : Nat) (T : Signed.Formula) {q : Program 1}
    (h : eval (two m T.code) z.test = program q) :
    eval (two m T.code) z.admission = program (Frozen.gate q T) :=
  GateCode.selectEq (RootCode.gateEval _ h) (RootCode.gateEval _ h)
    (Admission.extraEq (Admission.boundedEq m T))

theorem selectedEval (z : Fields) (k : Nat) (P Q : Ports) (m : Nat) (M : Funded.Model)
    (raw : eval (two m M.sentence.code) (P.unary 0) = program (legacyGate M k))
    (raw' : eval (two m M.sentence.code) (Q.unary 0) = program (legacyGate M k)) :
    eval (two m M.sentence.code) ((z.catalogFields k P).screenCode k Q) =
      program (selectedGate M k) :=
  (z.catalogFields k P).screenEval k Q _ raw'
    (admittedEval _ m M.sentence (ordinaryEval k P _ raw))

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
