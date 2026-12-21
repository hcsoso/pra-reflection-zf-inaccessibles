import TimeTravelZF.CertificateReplyEnclosed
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


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (atomProof result reading trueAt)
open SourceProgram.Checked (normalized quotedPair equalRow lessRow)
open TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Compare (same smaller Input)
variable {l t : Term 2}

namespace Positive

open ReplyAssembly (image output eleven)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (fields leafSlots witness)
theorem leafResult (j : Nat) (r : Fin 6 → Term 2) (l z a t : Term 2) :
    let s := layout r l z (value a) t
    image (direct s) (leafSlots j) = fields r l z (value a)
      (Pattern.expr s (witness j).value) (Pattern.expr s (witness j).tree) := by
  dsimp only
  exact eleven rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def atComparison (k j : Nat) (hr : ∀ i, Proof Ξ (expression w (r i)))
    (hl : Proof Ξ (expression w l)) (hz : Proof Ξ (expression w z))
    (ht : Proof Ξ (expression w t))
    (h : Row Ξ w g (replyAtom k j r l z (value a) t)) :
    let s := layout r l z (value a) t
    Row Ξ w g (output k r l z a (Pattern.expr s (witness j).value)
      (Pattern.expr s (witness j).tree)) := by
  have row := ReplyAssembly.atom (k := k) (directValid (layoutOk hr hl hz (valueOk a w) ht)) j h
  rw [leafResult] at row
  exact row

end Positive
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
