import TimeTravelZF.CertificateReplyAtom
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

def comparison (p : Positive Ξ w g page src pos z y i a) : Input Ξ w g i (numbers z) y :=
  ⟨p.ctx,Matching.numbersOk p.frame,p.tuple,p.matching⟩

def equality (k : Nat) (hr : ∀ j, Proof Ξ (expression w (r j))) (hl : Proof Ξ (expression w l))
    (p : Positive Ξ w g page src pos z y i (same a b)) :
    Row Ξ w g (replyAtom k 6 r l z (value (same a b)) (quotedPair a b)) := by
  have u := Bounds.transport (Bounds.atomicArity _) p.scope
  have v := Bounds.splitAt (Bounds.sameArity a b) u
  exact buildAtom k 6 (by decide) (by decide) p.ctx hr hl p.frame (valueOk _ _)
    (appTwo .pairCode (quoteOk _ v.conjLeft) (quoteOk _ v.conjRight))
    (equalRow (fromEnv p.ctx) (needLive p.scope)) (sameWrite p.comparison p.scope p.asserted)

def inequality (k : Nat) (hr : ∀ j, Proof Ξ (expression w (r j))) (hl : Proof Ξ (expression w l))
    (p : Positive Ξ w g page src pos z y i (smaller a b)) :
    Row Ξ w g (replyAtom k 7 r l z (value (smaller a b)) (quotedPair a b)) := by
  have u := Bounds.transport (Bounds.atomicArity _) p.scope
  have v := Bounds.splitAt (Bounds.lessArity a b) u
  exact buildAtom k 7 (by decide) (by decide) p.ctx hr hl p.frame (valueOk _ _)
    (appTwo .pairCode (quoteOk _ v.conjLeft) (quoteOk _ v.conjRight))
    (lessRow (fromEnv p.ctx) (needLive p.scope)) (smallerWrite p.comparison p.scope p.asserted)

end Positive
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
