import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTriggers

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal
open Support (clock)
variable {tape more : Term n}

def writeRise (tape i j yes body : Term n) :
    Extends (rise tape) (rise (write tape i j yes body)) := by
  have eq : rise (write tape i j yes body) =
      write (rise tape) (rise i) (rise j) (rise yes) (rise body) := by
    simp only [write,before,record,payload,Support.Check.Origin.pad,snoc,size,push,tagTerm,
      pair,rise,Term.numeral,Term.rename_binary,Term.rename_unary,Term.rename_zero,Term.rename_one]
  intro Γ k x hit
  rw [eq]
  exact grows _ _ _ _ _ hit

def issuedCode (s i j yes : Term n) :=
  let a := plus (count s) (.numeral 2)
  code a (.unary .succ a) i j yes

/-- Extend the same tape used by the active context and all earlier pages.
The proof stored in body is checked separately on the page at its tick. -/
def issueState (g yes body : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (state labels tape s log trees ctx xs cs))
    (left : Proof Δ (boundedSame s i x)) (right : Proof Δ (boundedSame s j y)) :
    let t := write tape i j yes body
    let dst := post N s g .zero
    Proof Δ (.conj (state (Support.Check.Origin.next labels (.numeral 2)) t dst log trees ctx xs cs)
      (check dst t (size t) x y (issuedCode s i j yes))) := by
  have len := writeSize N g i j yes body (State.sync h)
  exact .conjIntro
    (State.advance h (Joint.book joint) (.conjLeft (Joint.guard joint)) g (.numeral 2)
      (blankRise _ _) (writeRise _ _ _ _ _) len (Store.current old))
    (extend (fun a => a) (fitOfGap ((addZero _).eqTrans len.symmEq))
      (writeCheck N g yes body (State.sync h) left right))

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
