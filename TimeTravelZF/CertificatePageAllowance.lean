import TimeTravelZF.CertificateSignAdmission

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

def available (v : Term 2) := read v (fuel (.var 0))
def covers (v f : Term 2) := bound (available v) (grade (value f))

def coversOk (hv : Proof Δ (expression w v)) (f : Term 2) : Proof Δ (well w (covers v f)) :=
  boundOk (readOk hv _) (appOne gradeCode (valueOk _ _))

def negativeLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (tagTerm 8 (.var 1)))
    (.imp (lower (.var 2) (rank (.var 0))) (lower (.var 2) (required (.var 1))))) := by
  let A := Formula.eq (.var (n := 3) 0) (tagTerm 8 (.var 1))
  let B := lower (.var (n := 3) 2) (rank (.var 0))
  have e : Proof [B,A] A := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (replaceBound (.refl _) ((mapOne gradeCode e).eqTrans (negRank _))
    (.logical (.premise .zero))))

def existentialLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (tagTerm 11 (.var 1)))
    (.imp (lower (.var 2) (rank (.var 0))) (lower (.var 2) (rank (.var 1))))) := by
  let A := Formula.eq (.var (n := 3) 0) (tagTerm 11 (.var 1))
  let B := lower (.var (n := 3) 2) (rank (.var 0))
  have e : Proof [B,A] A := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (replaceBound (.refl _) ((mapOne gradeCode e).eqTrans (binderRank 1 _))
    (.logical (.premise .zero))))

def pairLaw (right : Bool) : Proof (n := 4) [] (.imp (.eq (.var 0) (joinCode 9 (.var 1) (.var 2)))
    (.imp (lower (.var 3) (rank (.var 0)))
      (lower (.var 3) (rank (if right then .var 2 else .var 1))))) := by
  let A := Formula.eq (.var (n := 4) 0) (joinCode 9 (.var 1) (.var 2))
  let B := lower (.var (n := 4) 3) (rank (.var 0))
  have e : Proof [B,A] A := .logical (.premise (.succ .zero))
  have h := replaceBound (.refl (.var 3)) ((mapOne gradeCode e).eqTrans (pairRank _ _))
    (show Proof [B,A] B from .logical (.premise .zero))
  refine .impIntro (.impIntro (extendBound h ?_))
  cases right
  · exact (maxBounds _ _).conjLeft
  · exact (maxBounds _ _).conjRight

def unaryArgs (hv : Proof Δ (expression w v)) (f a : Term 2) :
    ∀ j, Proof Δ (expression w (headArgs (value f) (value a) (available v) j)) :=
  fun j => Fin.cases (valueOk f w) (Fin.cases (valueOk a w)
    (Fin.cases (readOk hv _) (fun k => Fin.elim0 k))) j

def reserveChild (ctx : Proof Δ (envOk w g)) (hv : Proof Δ (expression w v))
    (h : Proof Δ (Bounds.inForm i (cons .one a))) (p : Row Δ w g (covers v (cons .one a))) :
    Row Δ w g (bound (available v) (successorCode (grade (value a)))) := by
  let l := Template.Standard.applyFixed (directValid (unaryArgs hv (cons .one a) a))
    (fromEnv ctx) negativeLaw
  let tag := negRow (fromEnv ctx) (needLive h)
  have out := boundOk (readOk hv (fuel (.var 0))) (appOne .succ (appOne gradeCode (valueOk a w)))
  have mid := arrowOk (coversOk hv (cons .one a)) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check tag.check) p.check⟩

def underBinder (ctx : Proof Δ (envOk w g)) (hv : Proof Δ (expression w v))
    (h : Proof Δ (Bounds.inForm i (cons (.numeral 3) a)))
    (p : Row Δ w g (covers v (cons (.numeral 3) a))) : Row Δ w g (covers v a) := by
  let l := Template.Standard.applyFixed (directValid (unaryArgs hv (cons (.numeral 3) a) a))
    (fromEnv ctx) existentialLaw
  let tag := exRow (fromEnv ctx) (needLive h)
  have out := coversOk hv a
  have mid := arrowOk (coversOk hv (cons (.numeral 3) a)) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check tag.check) p.check⟩

end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
