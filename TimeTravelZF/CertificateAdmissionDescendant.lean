import TimeTravelZF.CertificateAdmissionPosition

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open PRLogic PRA
open AnswerCode.Route.Service (rootWidth source localData)
open AnswerCode.Route.Compiler.Layout (localInputs)

/-- Recursive requests retain the source and width. No assumption about
the interpretation of the second variable is part of this interface. -/
class Rooted (Ξ₀ : List (Formula 2)) where
  valid : Proof Ξ₀ (Uniform.admissible rootWidth source)

instance : Rooted localInputs := ⟨localData.conjLeft⟩

end TimeTravelZF.Arithmetic.Certificate

namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open PRLogic PRA
variable {Ξ₀ : List (Formula 2)}
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open AnswerCode.Route.Compiler (permitted)
open SourceProgram.Checked.NumeralOrder (boundOk)
open SourceProgram.Checked.RankRead (grade charge)
open SourceProgram (value valueOk)
variable {i m f : Term 2}

open Inaccessible.Induction.NumericBridge.Tower (Site PairData)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (issuedRow issuedKey)
namespace Issue
variable {k : Nat}

open AnswerCode.Route.Enumeration (position permittedAt)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (source ρ localData)
variable {σ : Fin 10 → Term 2} {d : Term 2}

/-- The active formula can lie strictly below the claim that opened the service. -/
def descendant [Rooted Ξ₀] (z : Uniform.Fields) (k : Nat) (ctx : Proof Ξ₀ (envOk w g))
    (args : ∀ j, Proof Ξ₀ (expression w (σ j))) (src : σ 8 = value f)
    (pos : Proof Ξ₀ (AnswerCode.Route.Enumeration.position (catalogue source) d f))
    (valid : Proof Ξ₀ (Bounds.inForm i f))
    (pay : Row Ξ₀ w g (fits σ)) (tag : Row Ξ₀ w g (typed σ)) :
    Row Ξ₀ w g (yes (z.admission.subst ρ) (entry k σ)) := by
  have h := sourceRow k ctx args
  rw [src] at h
  rw [localGate]
  exact admitAt ctx (Pattern.exprProof σ args _) (RootCode.gateOk _)
    (permittedAt (Rooted.valid (Ξ₀ := Ξ₀)) pos valid) h (lateRow k ctx args) (priceRow k ctx args pay tag)

end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
