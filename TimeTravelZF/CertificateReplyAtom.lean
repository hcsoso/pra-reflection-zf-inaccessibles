import TimeTravelZF.CertificateReplyScene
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

def layout (r : Fin 6 → Term 2) (l z x t : Term 2) (j : Fin 10) :=
  if h : j.val < 6 then r ⟨j.val,h⟩ else if j.val = 6 then l else if j.val = 7 then z
    else if j.val = 8 then x else t

def layoutOk (hr : ∀ j, Proof Ξ (expression w (r j))) (hl : Proof Ξ (expression w l))
    (hz : Proof Ξ (expression w z)) (hx : Proof Ξ (expression w x))
    (ht : Proof Ξ (expression w t)) : ∀ j, Proof Ξ (expression w (layout r l z x t j)) := by
  intro j
  unfold layout
  split
  · exact hr _
  · split
    · exact hl
    · split
      · exact hz
      · split
        · exact hx
        · exact ht

def replyAtom (k j : Nat) (r : Fin 6 → Term 2) (l z x t : Term 2) :=
  Pattern.form (direct (layout r l z x t)) (result k j)

theorem readingEq (j : Nat) (lo : 5 < j) (hi : j < 8) (r : Fin 6 → Term 2)
    (l z x t : Term 2) :
    normalized j x t = Pattern.form (direct (layout r l z x t)) (reading j) := by
  rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl <;> rfl

def buildAtom (k j : Nat) (lo : 5 < j) (hi : j < 8)
    (ctx : Proof Ξ (envOk w g))
    (hr : ∀ j, Proof Ξ (expression w (r j))) (hl : Proof Ξ (expression w l))
    (hz : Proof Ξ (expression w z)) (hx : Proof Ξ (expression w x))
    (ht : Proof Ξ (expression w t))
    (tag : Row Ξ w g (normalized j x t)) (yes : Row Ξ w g (actual z x)) :
    Row Ξ w g (replyAtom k j r l z x t) := by
  let v := directValid (layoutOk hr hl hz hx ht)
  let law := Template.Standard.applyFixed v (fromEnv ctx) (atomProof k j lo hi)
  have ok := Pattern.formProof v.valid (result k j)
  have mid := arrowOk (actualOk hz hx) ok
  rw [readingEq j lo hi r l z] at tag
  exact ⟨_,applyRow ctx ok (applyRow ctx mid law.check tag.check) yes.check⟩

end Positive
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
