import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTraceOrder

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
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def supplyChecks {q : Nat} (ne : q ≠ 1) (w j i b x y arg : Term n)
    (edge : Proof Δ (boundedEdge s j (Facts.pt w i)))
    (tag : Proof Δ (tagged labels s (Facts.pt w i) (tagTerm q mark))) :
    let v := Env.extended false w j
    let f := joinCode 1 .zero (plus i .one)
    let g := joinCode 5 b .zero
    let c := node (header (Row.supply i b) arg w .zero)
      (pairProof v f g x y (atom v f x) (atom v g y)) .zero
    Proof Δ (.conj (Physical.ok s c) (Tree.ok labels tape bound s c)) := by
  have eq := Proof.conjLeft (Env.extendEq (Δ := Δ) false w j)
  have newPt := (Env.readMap eq .zero).eqTrans (Env.first _ _)
  have succ : Proof Δ (.eq (plus i .one) (.unary .succ i)) :=
    (addSucc i .zero).eqTrans (mapOne .succ (addZero _))
  have oldPt := (mapTwo getDefault eq succ).eqTrans (Env.next _ _ _)
  have phys := TriggerDraw.shiftEdge newPt.symmEq oldPt.symmEq edge
  have name := (headEqOf (Inputs.value (Proof.conjRight tag))).eqTrans (headEq _ _)
  have no : Proof Δ (requiredAt labels tape bound s j (Facts.pt w i) x) := by
    exact .impIntro (.impIntro (.absurd (.impElim (Anchor.distinct q 1 ne)
      ((PRA.under _ (PRA.under _ name.symmEq)).eqTrans assumeEq))))
  exact .conjIntro
    (Physical.object (Physical.combine
      (Physical.leaf (by decide) (Physical.membership phys))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))))
    (Tree.object (Tree.combine (Graph.emit (Graph.move newPt.symmEq oldPt.symmEq no))
      (Tree.leaf (by decide) (inactive (j := 1) (by decide)))))

def rowUp {b c : Num}
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (target : Proof Δ (mem ctx (joinCode 5 (val (num b)) a)))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt c b ∈ Γ)
    (denied : Proof Δ (mem ctx (neg (Row.supply a (val (num c))))))
    (path : Proof Δ (TraceOrder.valid s (Facts.pt w a) (Exit.get ctx xs (joinCode 5 (val (num b)) a)))) :
    let k := Truth.value w c
    let x := Exit.get ctx xs (joinCode 5 (val (num b)) a)
    let f := Row.supply a (val (num c))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (Row.smallerTree w a (val (num c)) k x)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) (.binary smallerValue k x) out) := by
  have J := Proof.conjLeft (Proof.conjLeft ok)
  have book := Joint.book J
  have top := Facts.lookupRow (c := b) old (Ledger.State.active book) target
  have safe := Atomic.row (Inspect.lookup old (Proof.conjRight (Joint.guard J)) target)
  have ar := Deep.current old (Joint.sound J)
  have board := Physical.State.board (Proof.conjLeft (Proof.conjRight (Proof.conjLeft ok)))
  have chosen := TraceOrder.earlier board (Joint.diag J) (.conjLeft top) path
    (Truth.comparison ar same hit)
  let k := Truth.value w c
  let x := Exit.get ctx xs (joinCode 5 (val (num b)) a)
  let l := tagTerm 1 (Row.retained k x)
  let r := tagTerm 1 (Row.suffix k x)
  let arg := tagTerm 3 (pair (Row.selected k x) (evidencePair l r))
  have checks := supplyChecks (tape := tape) (bound := size tape) (q := 3) (by decide)
    w (Row.selected k x) a (val (num c)) l r arg (.conjLeft chosen) (Subject.tag top)
  exact finishInstance ok old denied (Row.smallerValid _ (Joint.diag J) (.conjRight safe))
    (Ledger.rowUp (b := b) (c := c) old (Joint.guard J) (Joint.sound J) book target same hit denied)
    (smaller ar same hit top) (.conjLeft checks) (.conjRight checks)

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
