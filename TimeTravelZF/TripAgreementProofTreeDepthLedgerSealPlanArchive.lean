import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanMember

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
namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)

/-- The checks needed at the next opening, even if a second trip immediately
follows the first. Both clocks refer to the same archive. -/
def pages (labels tape N p s log : Term n) :=
  Formula.conj (.eq (size labels) (Support.clock s))
    (.conj (.eq (size tape) (Support.clock s))
      (.conj (Color.Checked.state s)
        (.conj (WidthCheck.valid s)
          (.conj (Match.valid labels tape N) (Records.valid labels tape N p s log)))))

def seed (N p : Term n) : Proof Δ (pages seedLabels seedLabels N p (Anchor.initial N) .zero) := by
  have len := Ledger.State.sync (Ledger.start (Δ := Δ) N)
  exact .conjIntro len (.conjIntro len (.conjIntro (Color.Checked.start N)
    (.conjIntro (WidthCheck.seed N) (.conjIntro (Match.start N) (Records.start N p)))))

namespace Pages
variable (ok : Proof Δ (pages labels tape N p s log))
include ok

def board : Proof Δ (Color.Checked.state s) := .conjLeft (.conjRight (.conjRight ok))
def lengths : Proof Δ (WidthCheck.valid s) := .conjLeft (.conjRight (.conjRight (.conjRight ok)))
def boundTo : Proof Δ (Match.valid labels tape N) :=
  .conjLeft (.conjRight (.conjRight (.conjRight (.conjRight ok))))
def records : Proof Δ (Records.valid labels tape N p s log) :=
  .conjRight (.conjRight (.conjRight (.conjRight (.conjRight ok))))

def trip (hit : Proof Δ (Travel.slot (fst s) k u))
    (dst : Proof Δ (Color.Checked.state (result s a d u v j z))) :
    Proof Δ (pages labels tape N p (result s a d u v j z) log) := by
  have eq : Proof Δ (.eq (Support.clock s) (Support.clock (result s a d u v j z))) :=
    mapOne Lists.size (pairFields.left _ _).symmEq
  exact .conjIntro ((Proof.conjLeft ok).eqTrans eq)
    (.conjIntro ((Proof.conjLeft (Proof.conjRight ok)).eqTrans eq)
      (.conjIntro dst (.conjIntro (WidthCheck.trip _ _ _ _ _ (lengths ok) hit)
        (.conjIntro (boundTo ok) (Records.trip _ _ _ _ _ _ (.conjLeft ok) (board ok) (records ok))))))

def resume (ticket : Proof Δ (Mixed.ticket N p s f x t)) :
    Proof Δ (pages labels tape N p (Mixed.boardFor s t) log) := by
  have ret := Denials.useLive (Proof.conjRight (Proof.conjRight (Proof.conjRight ticket)))
  exact trip ok ret.past (Color.Checked.resume ret (board ok))

end Pages

def preserve (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let a := note N s t tape x out
    Proof Δ (pages labels tape N p (Mixed.boardFor (dst N s t tape x) a) log) := by
  have old := Pages.records archive
  have past := Proof.conjLeft (Proof.conjRight (Records.lookup old guard))
  have legal := Match.legal D old (Pages.boundTo archive) (Pages.board archive) guard
  have mid := Pages.trip archive past (Proof.conjRight legal)
  have call := caller D (Pages.lengths archive) old guard parts
  exact Pages.resume mid (Proof.conjLeft (Proof.conjLeft call))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
