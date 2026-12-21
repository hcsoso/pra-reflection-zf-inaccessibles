import TimeTravelZF.CertificatePageKey

set_option autoImplicit false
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



open TreeScan (tagTerm joinCode replaceBound extendBound maxBounds)
open TreeScan.Travel.Denials (rank negRank pairRank binderRank)
open SourceProgram.Checked (normalized negRow exRow andRow)
open SourceProgram.Checked.RankRead (pairPremise pairPremiseEq)
open Script.Scan (needLive)
open ClaimCode.Operand (fourOk)
open Translation (split)
open ClaimCode.Matching (headArgs)
open AnswerCode.Route.Enumeration (descend)
variable {v : Term 2}

open SourceProgram.Checked.AllowanceRead (target)

def fill (τ : Fin 8 → Term 2) (f d : Term 2) (j : Fin 10) :=
  if h : j.val < 8 then τ ⟨j.val,h⟩ else if j.val = 8 then value f else target (descend d)

def fillOk {τ : Fin 8 → Term 2} (args : ∀ j, Proof Δ (expression w (τ j))) (f d : Term 2) :
    ∀ j, Proof Δ (expression w (fill τ f d j)) := by
  intro j
  unfold fill
  split
  · exact args _
  · split
    · exact valueOk f w
    · exact numeralOk w _

structure Accepted (Ξ₀ : List (Formula 2)) (z : Uniform.Fields) (w g r f d : Term 2) where
  expr : Proof Ξ₀ (expression w r)
  accepted : Row Ξ₀ w g (yes (z.admission.subst ρ) r)
  sourceField : Row Ξ₀ w g (equals (sourceAt r) (value f))
  keyField : Row Ξ₀ w g (equals (keyAt r) (target (issuedKey (descend d))))

def issue [Rooted Ξ₀] (z : Uniform.Fields) (k : Nat) {τ : Fin 8 → Term 2}
    (ctx : Proof Ξ₀ (envOk w g)) (args : ∀ j, Proof Ξ₀ (expression w (τ j)))
    (pos : Proof Ξ₀ (AnswerCode.Route.Enumeration.position (catalogue source) d (cons .one f)))
    (valid : Proof Ξ₀ (Bounds.inForm i (cons .one f)))
    (page : Row Ξ₀ w g (covers (τ 3) (cons .one f))) :
    Accepted Ξ₀ z w g (entry k (fill τ f d)) f d := by
  have h := fillOk args f d
  exact ⟨Pattern.exprProof _ h _, negativeAdmission z k ctx h rfl pos valid page,
    sourceRow k ctx h, keyRow k ctx h rfl⟩

end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
