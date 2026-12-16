import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRecordIssue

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

def tick (s e : Term n) := timeAt s (fst (rhs e))
def savedPage (s tape e : Term n) := fst (content tape (tick s e))
def savedFrame (s tape e : Term n) := fst (snd (content tape (tick s e)))
def savedFormula (s tape e : Term n) := fst (snd (snd (content tape (tick s e))))
def savedTree (s tape e : Term n) := snd (snd (snd (content tape (tick s e))))
def savedArg (e : Term n) := snd (snd (snd (rhs e)))

variable {e : Term n}

def lookup (old : Proof Δ (valid labels tape N p s log)) (h : Proof Δ (check s tape bound i j e)) :
    Proof Δ (.conj (Internal.lower bound (.unary .succ (tick s e)))
      (atTick labels tape N p s log (tick s e) (savedPage s tape e)
        (savedFrame s tape e) (savedFormula s tape e) (savedArg e) (savedTree s tape e))) := by
  have hit := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  exact .conjIntro (.conjLeft hit) (fetch old hit)

/-- Any accepted membership leaf targeting an insertion recovers the proof
on the recorded page, at a strictly smaller seal cutoff. -/
def fromMember (old : Proof Δ (valid labels tape N p s log))
    (tree : Proof Δ (ProofTree.valid N p s log y (tagTerm 1 f) e c))
    (h : Proof Δ (Tree.ok labels tape bound s c))
    (tag : Proof Δ (tagged labels s (Facts.pt y (rhs (tagTerm 1 f))) (Support.Check.Origin.label a xs))) :
    let k := tick s e
    let u := savedPage s tape e
    let out := savedTree s tape e
    Proof Δ (.conj (Internal.lower bound (.unary .succ k))
      (.conj (Travel.slot (fst s) k u)
        (.conj (Context.equalEnv (savedFrame s tape e) (Context.owner out))
          (.conj (TriggerDraw.verified labels N p (view s u) log (Context.owner out)
            (savedFormula s tape e) (savedArg e) out)
            (Tree.ok labels tape k (view s u) out))))) := by
  have data := lookup old (Tree.insertionRead tree h tag)
  exact .conjIntro (.conjLeft data) (.conjIntro (.conjLeft (.conjRight data))
    (Body.read (.conjRight (.conjRight data))))

def reopen (a d v j z : Term n) (old : Proof Δ (valid labels tape N p s log))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (h : Proof Δ (check s tape bound i b e)) :
    let u := savedPage s tape e
    Proof Δ (Body.holds labels tape (tick s e) N p (result s a d u v j z) log
      (savedFrame s tape e) (savedFormula s tape e) (savedArg e) (savedTree s tape e)) := by
  have data := Proof.conjRight (lookup old h)
  exact Body.restore _ _ _ _ _ (Stay.saved sync board (Color.slotMem (.conjLeft data))) (.conjRight data)

end Seal.Records
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
