import TimeTravelZF.TripAgreementProofTreeDepthLedgerBody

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

def supplyRise (labels k : Term n) : Extends (rise labels) (rise (supplyLabels labels k)) := by
  have e : rise (supplyLabels labels k) = supplyLabels (rise labels) (rise k) := by
    simp only [supplyLabels,Support.Check.Origin.pad,roll,rise,Term.rename_binary]
  intro Γ i x h
  rw [e]
  exact supplyExtends _ _ h

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.state N p s log stack trees ctx xs cs))
    (sound : Proof Δ (Deep.state log trees ctx xs cs))
    (book : Proof Δ (state labels s log trees ctx xs cs))
include old guard sound book

def rowUp {b c : Num} (target : Proof Δ (mem ctx (joinCode 5 (val (num b)) a)))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt c b ∈ Γ)
    (denied : Proof Δ (mem ctx (neg (Row.supply a (val (num c)))))) :
    let k := Truth.value w c
    let x := Exit.get ctx xs (joinCode 5 (val (num b)) a)
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (Row.supply a (val (num c)))
      (.binary smallerValue k x) (Row.smallerTree w a (val (num c)) k x)) := by
  have top := Facts.lookupRow (c := b) old (State.active book) target
  have safe := Atomic.row (Inspect.lookup old (Proof.conjRight guard) target)
  have diag : Diagonal Δ s := Color.Checked.read (Proof.conjRight (State.boards book))
  have h := smaller (Deep.current old sound) same hit top
  exact .conjIntro (Guard.rowUp old guard target diag denied)
    (.conjIntro (Deep.rowUp old sound diag (.conjRight safe) denied)
      (State.invoke book old (.conjLeft guard) denied (Row.smallerValid _ diag (.conjRight safe)) h))

def supply {b : Num} (hit : Proof Δ (mem ctx (tagTerm 4 a)))
    (denied : Proof Δ (mem ctx (neg (Row.supply a (val (num b)))))) :
    let entry := Bank.tokenAt ctx xs a
    let k := Truth.value w b
    let l := Term.unary .succ k
    let dst := output N s (Bank.base entry) l
    Proof Δ (together (supplyLabels labels l) N p dst log stack trees ctx ann refs cs
      (Row.supply a (val (num b))) (Bank.argument (count s) k entry)
      (Bank.bodyTree w a (val (num b)) (count s) k entry)) := by
  let x := Bank.tokenAt ctx xs a
  let k := Truth.value w b
  let l := Term.unary .succ k
  have top := Facts.lookupBank old (State.active book) hit
  have h := issued (a := b) N x (State.sync book) top
  have dst := State.advance book (Bank.base x) l (supplyRise labels l)
    (supplySize _ _ _ (State.sync book)) (.conjLeft guard) (Store.current old)
  exact .conjIntro (Guard.supply old guard hit denied)
    (.conjIntro (Deep.supply old sound denied)
      (State.invoke dst (Store.advance (Bank.base x) k old) (Guard.draw _ _ (.conjLeft guard))
        denied (Bank.issued _ _ _ _ _ _ _ _ _) h))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
