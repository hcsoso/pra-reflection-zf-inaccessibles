import TimeTravelZF.CertificatePageAllowance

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

def underPair (ctx : Proof Δ (envOk w g)) (hv : Proof Δ (expression w v))
    (h : Proof Δ (Bounds.inForm i (split (.numeral 2) a b)))
    (p : Row Δ w g (covers v (split (.numeral 2) a b))) :
    Row Δ w g (covers v a) × Row Δ w g (covers v b) := by
  let u := split (.numeral 2) a b
  have args := fourOk (valueOk u w) (valueOk a w) (valueOk b w) (readOk hv (fuel (.var 0)))
  have premise : Row Δ w g (pairPremise (value u) (value a) (value b) (available v)) := by
    rw [pairPremiseEq]
    exact andRow (fromEnv ctx) (needLive h)
  let left := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (pairLaw false)
  let right := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (pairLaw true)
  have aOk := coversOk hv a
  have bOk := coversOk hv b
  have current := coversOk hv u
  exact (⟨_,applyRow ctx aOk (applyRow ctx (arrowOk current aOk) left.check premise.check) p.check⟩,
    ⟨_,applyRow ctx bOk (applyRow ctx (arrowOk current bOk) right.check premise.check) p.check⟩)

def negativeAdmission [Rooted Ξ₀] (z : Uniform.Fields) (k : Nat) (ctx : Proof Ξ₀ (envOk w g))
    (args : ∀ j, Proof Ξ₀ (expression w (σ j))) (src : σ 8 = value f)
    (pos : Proof Ξ₀ (AnswerCode.Route.Enumeration.position (catalogue source) d (cons .one f)))
    (valid : Proof Ξ₀ (Bounds.inForm i (cons .one f)))
    (page : Row Ξ₀ w g (covers (σ 3) (cons .one f))) :
    Row Ξ₀ w g (yes (z.admission.subst ρ) (entry k σ)) := by
  have pay := reserveChild ctx (args 3) valid page
  have child := AnswerCode.Route.Enumeration.child pos (AnswerCode.Route.Enumeration.negative f)
  refine verifyIssued z k ctx args src child (Bounds.transport (Bounds.negativeArity f) valid) ?_
  have e : fits σ = bound (available (σ 3)) (successorCode (grade (σ 8))) := by rfl
  rw [e,src]
  exact pay

end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
