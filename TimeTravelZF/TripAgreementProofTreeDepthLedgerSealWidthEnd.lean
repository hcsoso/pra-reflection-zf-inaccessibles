import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealWidthStep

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
namespace Seal.WidthCheck
open Color.Boards (firstPage secondPage first second pagesEq double single castEntries)

def leftSeed (N : Term n) : Proof Δ (sized (fst (Anchor.initial N)) (leftDot N)) := by
  have time : Proof Δ (.eq (Travel.stamp (leftDot N)) .zero) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hist : Proof Δ (.eq (history (leftDot N)) .zero) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  refine give ((mapTwo Lists.lookup (.refl _) time).eqTrans (first (pagesEq N))) ?_
  exact mapOne Lists.size (hist.eqTrans (pairFields.left _ _).symmEq)

def rightSeed (N : Term n) : Proof Δ (sized (fst (Anchor.initial N)) (rightDot N)) := by
  let a := rightDot N
  let s := Anchor.initial N
  let u := secondPage N
  have time : Proof Δ (.eq (Travel.stamp a) .one) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hist : Proof Δ (.eq (history a) (push .zero .zero)) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  have past : Proof Δ (Travel.slot (fst s) (Travel.stamp a) u) :=
    (mapTwo Lists.lookup (.refl _) time).eqTrans (second (pagesEq N))
  refine give past ?_
  have len := (mapOne Lists.size hist).eqTrans ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))
  exact len.eqTrans ((mapOne Lists.size (pairFields.left _ _)).eqTrans
    ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))).symmEq

def seed (N : Term n) : Proof Δ (valid (Anchor.initial N)) := by
  have ds := (mapOne .leftCode (seedBoard (Δ := Δ) N)).eqTrans (pairFields.left _ _)
  have l := emit (leftSeed (Δ := Δ) N)
  refine .conjIntro (castEntries ds (double l (emit (rightSeed N))))
    (castEntries (pagesEq N) (double (emitPage ?_) (emitPage ?_)))
  · exact castEntries (pairFields.left _ _) (Entries.nil _ _)
  · exact castEntries (pairFields.left _ _) (single l)

variable {tape bound e : Term n}
def exactShift (ok : Proof Δ (valid s)) (old : Proof Δ (Records.valid labels tape N p s log))
    (h : Proof Δ (check s tape bound x y e)) :
    Proof Δ (.eq (.binary markWidth s (fst (rhs e))) (width (Records.savedPage s tape e))) := by
  have loc := readLoc (Proof.conjLeft (Proof.conjRight h))
  have page := Proof.conjLeft (Proof.conjRight (Records.lookup old h))
  exact (Travel.markSize loc.mark).eqTrans (read (get (.conjLeft ok) loc.mark) page)

end Seal.WidthCheck

namespace Seal.Match
open Support.Check.Origin (insMatrix label)

variable {tape bound e ps : Term n}

open Records (savedPage savedFrame savedFormula savedArg savedTree)
open Support.Check (rep)
open Support.Check.Scope (argsOf bodyOf)

def machineLeft (D : Support.Check.Origin.Side Δ N s labels f t r
      (Support.Check.Origin.leftHole (bodyOf (Annotation.frame t))))
    (tag : Proof Δ (SetLog.tag t 3))
    (old : Proof Δ (Records.valid labels tape N p (Mixed.boardFor s t) log))
    (boundOk : Proof Δ (valid labels tape N))
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t)))
    (lengths : Proof Δ (WidthCheck.valid (Mixed.boardFor s t)))
    (sync : Proof Δ (.eq (size labels) (Support.clock (Mixed.boardFor s t))))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound x (rep (Annotation.frame t)) e)) :
    let v := Annotation.frame t
    let u := Mixed.boardFor s t
    let dst := destination N u tape e (rep v) (Exit.key v)
    let z := savedPage u tape e
    let w := savedFrame u tape e
    let src := savedFormula u tape e
    Proof Δ (.conj (boundTo N z (member e) (pivot e) (Exit.key v) (bodyOf v) (argsOf v) w src)
      (.conj (Body.holds labels tape (Records.tick u e) N p dst log w src (savedArg e) (savedTree u tape e))
        (ObjectWalk.Joint.valid src (insMatrix (bodyOf v)) dst (Env.obj w)
          (shift (push x (push (rep v) (argsOf v))) (.binary markWidth u (fst (rhs e))))))) := by
  have actual := WidthCheck.exactShift lengths old guard
  have pairProof := left D tag old boundOk board sync guard
  exact .conjIntro (.conjLeft pairProof) (.conjIntro (.conjLeft (.conjRight pairProof))
    (ObjectWalk.Reverse.resetRight (mapTwo shiftSlots (.refl _) actual)
      (.conjRight (.conjRight pairProof))))

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
