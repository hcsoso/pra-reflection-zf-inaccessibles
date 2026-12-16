import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatchIssue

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

open Records (savedPage savedFrame savedFormula savedArg savedTree)
open Support.Check (rep)
open Support.Check.Scope (argsOf bodyOf)

def destination (N s tape e y k : Term n) :=
  result s (Support.point N y k .zero) (markDot s e) (savedPage s tape e)
    (Support.point N (pivot e) k .zero) (pivot e) (.unary .succ y)

/-- The stamp is read from the actual target and the mark history, without
assuming that the receiver and the frozen pivot have the same index. -/
def reply (old : Proof Δ (Records.valid labels tape N p s log)) (boundOk : Proof Δ (valid labels tape N))
    (board : Proof Δ (Color.Checked.state s)) (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (guard : Proof Δ (check s tape bound x y e))
    (key : Proof Δ (Travel.slot (dots s) y (Support.point N y k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label c ps)))
    (fit : Proof Δ (Support.Check.Scope.oneArg y ps c)) :
    let dst := destination N s tape e y k
    let width₀ := width (savedPage s tape e)
    let w := savedFrame s tape e
    let f := savedFormula s tape e
    Proof Δ (.conj (boundTo N (savedPage s tape e) (member e) (pivot e) k c ps w f)
      (.conj (Body.holds labels tape (Records.tick s e) N p dst log w f (savedArg e) (savedTree s tape e))
        (ObjectWalk.Joint.valid f (insMatrix c) dst (Env.obj w)
          (shift (push x (push y ps)) width₀)))) := by
  have page := Proof.conjLeft (Proof.conjRight (Records.lookup old guard))
  have data := identify board guard page (fetch boundOk guard) key hit
  exact .conjIntro data (.conjIntro (Records.reopen _ _ _ _ _ old sync board guard)
    (compare _ board guard key fit data))

def left (D : Support.Check.Origin.Side Δ N s labels f t r
      (Support.Check.Origin.leftHole (bodyOf (Annotation.frame t))))
    (tag : Proof Δ (SetLog.tag t 3))
    (old : Proof Δ (Records.valid labels tape N p (Mixed.boardFor s t) log))
    (boundOk : Proof Δ (valid labels tape N))
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t)))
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
          (shift (push x (push (rep v) (argsOf v))) (width z))))) := by
  have shape := Proof.conjRight (Proof.conjRight (Proof.conjRight D.reply.frame))
  exact reply old boundOk board sync guard D.reply.page.dots.now D.entry
    (.impElim (.conjLeft (.conjRight shape)) tag)

end Seal.Match
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
