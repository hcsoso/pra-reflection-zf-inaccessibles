import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullDraw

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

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
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have book := Joint.book J
  have top := Facts.lookupRow (c := b) old (Ledger.State.active book) target
  have safe := Atomic.row (Inspect.lookup old (Proof.conjRight (Joint.guard J)) target)
  have ar := Deep.current old (Joint.sound J)
  have board := Physical.State.board (Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft ok))))
  have chosen := TraceOrder.earlier board (Joint.diag J) (.conjLeft top) path
    (Truth.comparison ar same hit)
  let k := Truth.value w c
  let x := Exit.get ctx xs (joinCode 5 (val (num b)) a)
  let l := tagTerm 1 (Row.retained k x)
  let r := tagTerm 1 (Row.suffix k x)
  let arg := tagTerm 3 (pair (Row.selected k x) (evidencePair l r))
  have payload := TraceOrder.earlierPayload board (Joint.diag J) top path (Truth.comparison ar same hit)
  exact finish ok old denied (Row.smallerValid _ (Joint.diag J) (.conjRight safe))
    (smaller ar same hit top) (Inspect.smaller k safe)
    (supplyTree w (Row.selected k x) a (val (num c)) l r arg (.conjRight chosen) (.conjRight payload))
    (LeftPlan.rowUp (b := b) (c := c) old (.conjLeft ok) target same hit denied path)

def supply {b : Num}
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 4 a)))
    (denied : Proof Δ (mem ctx (neg (Row.supply a (val (num b))))))
    (link : Proof Δ (boundedEdge s (Bank.top (Bank.tokenAt ctx xs a)) (Facts.pt w a))) :
    let x := Bank.tokenAt ctx xs a
    let k := Truth.value w b
    let l := Term.unary .succ k
    let dst := output N s (Bank.base x) l
    let f := Row.supply a (val (num b))
    let c := Bank.bodyTree w a (val (num b)) (count s) k x
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (completeAt (supplyLabels labels l) (Support.Check.Origin.next tape l)
      N p dst log stack trees (pick ctx ann (neg f)) (pick ctx refs (neg f))
      (Bank.argument (count s) k x) out) := by
  let x := Bank.tokenAt ctx xs a
  let k := Truth.value w b
  let l := Term.unary .succ k
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have book := Joint.book J
  have sync := Ledger.State.sync book
  have top := Facts.lookupBank old (Ledger.State.active book) hit
  have safe := Atomic.bank (Inspect.lookup old (Proof.conjRight (Joint.guard J)) hit)
  have path := IssueOrder.traceAt N k safe link
  have post := labeledDraw (Bank.base x) k ok (Store.current old)
    (supplyExtends labels l) (supplyRise labels l) (supplySize _ _ _ sync)
  let chain := Bank.trace (count s) k
  have payload := TraceOrder.issuedPayload N k (Bank.owner x) sync safe link
  exact finish post (Store.advance (Bank.base x) k old) denied (Bank.issued _ _ _ _ _ _ _ _ _)
    (Ledger.issued (a := b) N x sync top) (Inspect.supply N k safe)
    (supplyTree w (plus (count s) k) a (val (num b)) (tagTerm 1 (push (Bank.owner x) chain))
      (tagTerm 1 chain) (Bank.argument (count s) k x) (.conjLeft path) (.conjRight payload))
    (LeftPlan.supply (b := b) old (.conjLeft ok) hit denied link)

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
