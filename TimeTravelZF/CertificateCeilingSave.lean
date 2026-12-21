import TimeTravelZF.CertificateCeilingShift
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 1800000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open Path.ArithmeticRead.Logic.Machine (truthValid truthAnd)
open Path.ArithmeticRead.Logic.Machine.Denied (Challenge pairLaw)
open Template (HistoryRow pairMove)
open Translation (split)
open Bounds (inForm)
open Matching (linksAt numbers)
variable {i y : Term n} {L : HistoryInduction.Language}



open Admission.Verify.Issue (covers coversOk underPair underBinder reserveChild)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Enumeration (descend extent)
variable {Ξ : List (Formula 2)} {base C page pos src levelWidth : Term 2}

open Path.ArithmeticRead.Logic.Machine (truthNeg truthMove)
open Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth fits)
variable {w g u f x c z y i a b : Term 2} {r : Fin 6 → Term 2}

open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (source)
open Admission.Verify.Issue (Accepted fill screen cleanAt)
open Admission.Verify.Ceiling (due HeaderBound)
open SourceProgram.Checked.NumeralOrder (bound)

namespace Positive

variable {pages board input : Term 2} {τ : Fin 8 → Term 2}

def fundedSave (h : Positive localInputs w g (τ 3) source pos (τ 7) y i (cons .one a))
    (fields : Uniform.Fields) (k : Nat)
    (args : ∀ j, Proof localInputs (expression w (τ j)))
    (hp : Proof localInputs (expression w pages)) (hb : Proof localInputs (expression w board))
    (header : HeaderBound localInputs k w (τ 0) input) :
    Challenge localInputs w g (τ 7) y i a ×
    Accepted fields w g (Admission.Verify.Issue.entry k (fill τ a pos)) a pos ×
    Row localInputs w g (cleanAt (screen k pages board) (fill τ a pos) a) ×
    Row localInputs w g (bound (τ 0) (due a)) :=
  ⟨h.challenge,Admission.Verify.Ceiling.certify fields k h.ctx args hp hb h.located h.scope h.fuel
    header.valid (header.pay h.ctx)⟩

end Positive

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
