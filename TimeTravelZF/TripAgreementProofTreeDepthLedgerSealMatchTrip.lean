import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatchReply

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

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

open Records (savedPage savedFrame savedFormula)
open Support.Check (rep)
open Support.Check.Scope (bodyOf)

def upper (N y k : Term n) := Support.point N (.unary .succ y) (.unary .succ k) .one
def full (N y k : Term n) : Proof Δ (.eq (credit (Support.point N y k .zero)) N) :=
  Annotation.head (Annotation.tail (pairFields.right _ _))

def companionAt (N y k : Term n) :
    Proof Δ (companion y (Support.point N y k .zero) (upper N y k)) := by
  have hist : Proof Δ (.eq (history (upper N y k)) (indices (.unary .succ y))) :=
    Annotation.tail (Annotation.tail (pairFields.right _ _))
  exact mates (hist.eqTrans ((rangeNext y).eqTrans
    (mapTwo Batch.extend (.refl _) (historyAt _ _ _).symmEq))) (pairFields.left _ _)

/-- The paying pair belongs to the current insertion. The other pair
comes from the copied seal. Their upper coordinates can be different. -/
def guards (old : Proof Δ (Records.valid labels tape N p s log)) (boundOk : Proof Δ (valid labels tape N))
    (guard : Proof Δ (check s tape bound x y e))
    (key : Proof Δ (Travel.slot (dots s) y (Support.point N y k .zero)))
    (top : Proof Δ (Travel.slot (dots s) (.unary .succ y) (upper N y k)))
    (paid : Proof Δ (Internal.lower N .one)) :
    let d := markDot s e
    let u := savedPage s tape e
    let j := pivot e
    Travel.Guards Δ N s y (.unary .succ y) (lhs e) (fst (rhs e)) j
      (Support.point N y k .zero) (upper N y k) (point s (lhs e)) d u
      (Support.point N j (index u j) .zero) (image d j) := by
  have live := readLoc (Proof.conjLeft (Proof.conjRight guard))
  have loc := Proof.conjRight (Proof.conjLeft (Proof.conjRight (Proof.conjRight guard)))
  have past := Proof.conjLeft (Proof.conjRight (Records.lookup old guard))
  exact ⟨key,top,live.key,live.mark,companionAt _ _ _,live.shape.keyRoof,
    mates live.shape.last live.shape.markRoof,past,.conjLeft (fetch boundOk guard),
    .conjLeft loc,positiveOf (replaceBound (full _ _ _).symmEq (.refl _) paid),
    full _ _ _,.conjRight (.conjRight (.conjRight loc))⟩

def leftMove (y e : Term n) := Travel.move y (.unary .succ y) (lhs e) (fst (rhs e)) (pivot e)

def legal (D : Support.Check.Origin.Side Δ N s labels f t r
      (Support.Check.Origin.leftHole (bodyOf (Annotation.frame t))))
    (old : Proof Δ (Records.valid labels tape N p (Mixed.boardFor s t) log))
    (boundOk : Proof Δ (valid labels tape N))
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t)))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound x (rep (Annotation.frame t)) e)) :
    let u := Mixed.boardFor s t
    let y := rep (Annotation.frame t)
    let dst := destination N u tape e y (Exit.key (Annotation.frame t))
    Proof Δ (.conj (.eq (.ternary Batch.runBlock N (.unary .succ u) (push (leftMove y e) .zero))
      (.unary .succ dst)) (Color.Checked.state dst)) := by
  have src := D.reply.page.dots
  have page := Proof.conjLeft (Proof.conjRight (Records.lookup old guard))
  have data := identify board guard page (fetch boundOk guard) src.now D.entry
  have paid := extendBound D.reply.paid (Denials.positive _)
  have ok := guards old boundOk guard src.now src.key paid
  have exactTrip : Travel.Guards Δ N (Mixed.boardFor s t) (rep (Annotation.frame t))
      (.unary .succ (rep (Annotation.frame t))) (lhs e) (fst (rhs e)) (pivot e)
      (Support.point N (rep (Annotation.frame t)) (Exit.key (Annotation.frame t)) .zero)
      (upper N (rep (Annotation.frame t)) (Exit.key (Annotation.frame t)))
      (point (Mixed.boardFor s t) (lhs e)) (markDot (Mixed.boardFor s t) e)
      (savedPage (Mixed.boardFor s t) tape e) (Support.point N (pivot e) (Exit.key (Annotation.frame t)) .zero)
      (image (markDot (Mixed.boardFor s t) e) (pivot e)) :=
    ⟨ok.key,ok.upper,ok.first,ok.mark,ok.left,ok.roof,ok.right,ok.past,.conjLeft data,
      ok.image,ok.paid,full _ _ _,ok.identified⟩
  exact .conjIntro (Travel.block exactTrip) (Color.Checked.trip exactTrip board)

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
