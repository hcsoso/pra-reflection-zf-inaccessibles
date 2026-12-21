import TimeTravelZF.CertificateAdmissionRecord

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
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

open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (body)
variable {σ : Fin 10 → Term 2}

def entry (k : Nat) (σ : Fin 10 → Term 2) := Pattern.expr σ (record k)

theorem srcEq (σ : Fin 10 → Term 2) (x : Term 10) :
    Pattern.form (direct σ) (.eq (sourceF x) (.var 8)) =
      equals (sourceAt (Pattern.expr σ x)) (σ 8) := by rfl

theorem lateEq (σ : Fin 10 → Term 2) (x : Term 10) :
    Pattern.form (direct σ) (Frozen.late x) = lateAt (Pattern.expr σ x) := by rfl

theorem priceEq (σ : Fin 10 → Term 2) (x : Term 10) :
    Pattern.form (direct σ) (Frozen.priced x) = pricedAt (Pattern.expr σ x) := by rfl

def fits (σ : Fin 10 → Term 2) := Pattern.form (direct σ) room
def typed (σ : Fin 10 → Term 2) := Pattern.form (direct σ) signs

def sourceRow (k : Nat) (ctx : Proof Δ (envOk w g)) (args : ∀ j, Proof Δ (expression w (σ j))) :
    Row Δ w g (equals (sourceAt (entry k σ)) (σ 8)) := by
  rw [entry,← srcEq]
  exact Template.Standard.applyFixed (directValid args) (fromEnv ctx) (readSource k)

def lateRow (k : Nat) (ctx : Proof Δ (envOk w g)) (args : ∀ j, Proof Δ (expression w (σ j))) :
    Row Δ w g (lateAt (entry k σ)) := by
  rw [entry,← lateEq]
  exact Template.Standard.applyFixed (directValid args) (fromEnv ctx) (readLate k)

def priceRow (k : Nat) (ctx : Proof Δ (envOk w g)) (args : ∀ j, Proof Δ (expression w (σ j)))
    (pay : Row Δ w g (fits σ)) (tag : Row Δ w g (typed σ)) :
    Row Δ w g (pricedAt (entry k σ)) := by
  rw [entry,← priceEq]
  have v := directValid args
  let l := Template.Standard.applyFixed v (fromEnv ctx) (readPrice k)
  have out := Pattern.formProof v.valid (Frozen.priced (record k))
  have mid := arrowOk (Pattern.formProof v.valid signs) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check pay.check) tag.check⟩

def admitted (z : Uniform.Fields) (k : Nat) (ctx : Proof localInputs (envOk w g))
    (args : ∀ j, Proof localInputs (expression w (σ j))) (src : σ 8 = value body)
    (pay : Row localInputs w g (fits σ)) (tag : Row localInputs w g (typed σ)) :
    Row localInputs w g (yes (z.admission.subst AnswerCode.Route.Service.ρ) (entry k σ)) := by
  let h := sourceRow k ctx args
  rw [src] at h
  exact localAdmission z ctx (Pattern.exprProof σ args _) h
    (lateRow k ctx args) (priceRow k ctx args pay tag)

end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
