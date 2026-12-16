import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRecordPad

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

namespace Seal.Records
variable {tape more : Term n}
variable {bound : Term n}

def page (N g : Term n) (sync : Proof Δ (.eq (size tape) (Support.clock s))) :
    Proof Δ (Travel.slot (fst (Exit.dst N s g)) (size (before tape)) (Exit.page N s g)) := by
  let a := Anchor.index s g
  have eq := writeSize N a .zero .zero .zero .zero sync
  have idx := Proof.impElim (Proof.succInj _ _)
    ((Birth.length _ _).symmEq.eqTrans (eq.eqTrans (markTick _ _ _)))
  exact (mapTwo Lists.lookup (.refl _) idx).eqTrans (drawReserve N s a .zero).page

def newTape (tape N s g i j w f x c : Term n) :=
  write tape i j x (body (Exit.page N s g) w f c)

/-- The record body contains the exact argument tree, its frame and formula,
and the page read from the archive at the new record's own position. -/
def writeValid (g i j : Term n)
    (sync : Proof Δ (.eq (size tape) (Support.clock s)))
    (book : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (old : Proof Δ (valid labels tape N p s log))
    (arg : Proof Δ (TriggerDraw.verified labels N p s log w f x c))
    (checked : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    Proof Δ (valid (Support.Check.Origin.next labels (.numeral 2))
      (newTape tape N s g i j w f x c) N p (Exit.dst N s g) log) := by
  let b := body (Exit.page N s g) w f c
  have A := Ledger.State.sync book
  have B := Ledger.State.boards book
  have earlier := draw (Anchor.index s g) (.numeral 2) (blankRise labels (.numeral 2))
    (writeRise tape i j x b) A B old
  have saved := Body.birth g i j b (Stay.current A B) arg checked
  exact Entries.append
    (padAll .one (emptyRow _ _ _ _ _ _) (padAll (.numeral 2) (emptyRow _ _ _ _ _ _) earlier))
    (encode (store (.conjIntro (page N g sync) saved)))

def issue (g i j : Term n)
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (state labels tape s log trees ctx xs cs))
    (old : Proof Δ (valid labels tape N p s log))
    (left : Proof Δ (boundedSame s i a)) (right : Proof Δ (boundedSame s j b))
    (arg : Proof Δ (TriggerDraw.verified labels N p s log v f x c))
    (ok : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    let names := Support.Check.Origin.next labels (.numeral 2)
    let t := newTape tape N s g i j v f x c
    let dst := Exit.dst N s g
    Proof Δ (.conj (state names t dst log trees ctx xs cs)
      (.conj (check dst t (size t) a b (issuedCode s i j x))
        (valid names t N p dst log))) := by
  have step := issueState (Anchor.index s g) x (body (Exit.page N s g) v f c) data joint h left right
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjRight step)
    (writeValid g i j (State.sync h) (Joint.book joint) old arg ok))

end Seal.Records
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
