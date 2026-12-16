import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBodyPage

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

namespace Seal.Body
variable {tape more bound limit : Term n}
open TriggerDraw (verified)
open Minimum.Reply (front)

open Support.Check.Origin (padSize)

def beforeBound (tape : Term n) : Proof Δ (Internal.lower (size (before tape)) (size tape)) :=
  extendBound (fitOfGap (padSize _ _).symmEq) (fitOfGap (padSize _ _).symmEq)

/-- The argument is already checked at the previous cutoff. Saving it at
the new record's own index permits no references to that record. -/
def birth (g i j body : Term n)
    (sync : Proof Δ (Stay.synced labels s))
    (arg : Proof Δ (verified labels N p s log w f x c))
    (h : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    let t := write tape i j x body
    let u := Exit.page N s g
    let dst := Exit.dst N s g
    Proof Δ (holds (Support.Check.Origin.next labels (.numeral 2)) t (size (before tape)) N p
      (view dst u) log w f x c) :=
  save g (blankRise _ _) (writeRise _ _ _ _ _) (beforeBound _) sync (store arg h)

def issue (g i j body : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (state labels tape s log trees ctx xs cs))
    (left : Proof Δ (boundedSame s i a)) (right : Proof Δ (boundedSame s j b))
    (arg : Proof Δ (verified labels N p s log v f x c))
    (ok : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    let names := Support.Check.Origin.next labels (.numeral 2)
    let t := write tape i j x body
    let dst := Exit.dst N s g
    Proof Δ (.conj (state names t dst log trees ctx xs cs)
      (.conj (check dst t (size t) a b (issuedCode s i j x))
        (holds names t (size (before tape)) N p (view dst (Exit.page N s g)) log v f x c))) := by
  have step := issueState (Anchor.index s g) x body old joint h left right
  have book := Joint.book joint
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjRight step)
    (birth _ _ _ _ (Stay.current (Ledger.State.sync book) (Ledger.State.boards book)) arg ok))

end Seal.Body
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
