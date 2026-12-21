import TimeTravelZF.CertificateCleanCertificate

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

open SourceProgram.Checked.AllowanceRead (target)


open Inaccessible.Induction.NumericBridge.Tower.Runtime (receiver)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open SourceProgram.Checked.CleanRead.Build (visible certificate)

def savedObjects : Term 10 := TreeScan.Env.obj (receiver (issuedKey (.var 9)) (.var 7))
def currentObjects : Term 10 := TreeScan.Env.obj (.var 7)

def cleanAt (board : Term 2) (σ : Fin 10 → Term 2) (f : Term 2) :=
  visible f board (Pattern.expr σ savedObjects) (Pattern.expr σ currentObjects)

def cleanRow {board : Term 2} (ctx : Proof Δ (envOk w g))
    (args : ∀ j, Proof Δ (expression w (σ j)))
    (hb : Proof Δ (expression w board)) (valid : Proof Δ (Bounds.inForm i f)) :
    Row Δ w g (cleanAt board σ f) :=
  certificate ctx valid hb (Pattern.exprProof σ args savedObjects)
    (Pattern.exprProof σ args currentObjects)

def screen (k : Nat) (pages board : Term 2) :=
  Pattern.expr (Fin.cases pages (Fin.cases board Fin.elim0)) (snapshot k (.var 0) (.var 1))

def screenOk {pages board : Term 2} (k : Nat) (p : Proof Δ (expression w pages))
    (b : Proof Δ (expression w board)) : Proof Δ (expression w (screen k pages board)) :=
  Pattern.exprProof (Fin.cases pages (Fin.cases board Fin.elim0))
    (fun j => Fin.cases p (Fin.cases b (fun l => Fin.elim0 l)) j) _

variable {pages board : Term 2} {τ : Fin 8 → Term 2}

def prepare (z : Uniform.Fields) (k : Nat)
    (ctx : Proof localInputs (envOk w g)) (args : ∀ j, Proof localInputs (expression w (τ j)))
    (hp : Proof localInputs (expression w pages)) (hb : Proof localInputs (expression w board))
    (pos : Proof localInputs (AnswerCode.Route.Enumeration.position (catalogue source) d (cons .one f)))
    (valid : Proof localInputs (Bounds.inForm i (cons .one f)))
    (page : Row localInputs w g (covers (τ 3) (cons .one f))) :
    Accepted z w g (entry k (fill τ f d)) f d ×
    Row localInputs w g (cleanAt (screen k pages board) (fill τ f d) f) :=
  ⟨issue z k ctx args pos valid page,
    cleanRow ctx (fillOk args f d) (screenOk k hp hb) (Bounds.transport (Bounds.negativeArity f) valid)⟩

end Issue
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
