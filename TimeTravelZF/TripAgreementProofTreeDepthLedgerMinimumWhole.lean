import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumSafeguards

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

namespace Minimum.Build

def changeTest {op : Program 2} (e : Proof Δ (.eq a b)) (h : Proof Δ (aligned op a ctx xs cs)) :
    Proof Δ (aligned op b ctx xs cs) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    ((mapTwo (Inputs.check (Inputs.inspect op)) (.refl _)
      (mapTwo .pairCode e.symmEq (.refl _))).eqTrans (.conjRight (.conjRight h))))

def activeChecks (A : F) (labels N p b s d w j z : Term n) :=
  Ledger.checks labels N p s (book z) (savedPackets z) (savedProofs z)
    (contextAt A j) (stackAt d (count b) w j) (proofs z)

def closeChecks (A : F)
    (e : Proof Δ (.eq (board N b s j) s))
    (base : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (h : Proof Δ (safeguards A N p b s d w j z labels)) :
    Proof Δ (activeChecks A labels N p b s d w j z) := by
  have ar := Proof.conjLeft h
  have act := Proof.conjRight h
  exact .conjIntro (.conjIntro (.conjLeft ar) (changeTest e (.conjLeft act)))
    (.conjIntro (.conjIntro (.conjLeft (.conjRight ar)) (.conjLeft (.conjRight act)))
      (.conjIntro (State.sync base) (.conjIntro (State.boards base)
        (.conjIntro (.conjRight (.conjRight ar))
          (changeTest (mapTwo .pairCode (.refl _) e) (.conjRight (.conjRight act)))))))

def whole (A : F) (labels N p b s d w j z : Term n) :=
  Formula.conj (activeStore A N p b s d w j z) (activeChecks A labels N p b s d w j z)

def generation (A : F) (N s x k d w c log stack trees : Term n) :=
  run A (.unary .succ k) (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w

/-- The old denial is selected from the physical context. Both inductions
use the same program, hence the log and proof lists are literally shared. -/
def build (A : F) (x k : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg (goal A)))) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    Proof Δ (whole A (Support.Check.Origin.next labels (lengthTwo k)) N p
      (mid N s x (lengthTwo k)) (post N s x k) d w (.unary .succ k) z) := by
  have current := Store.current store
  have old := Context.select current denied
  have ar := Proof.conjLeft (Proof.conjRight store)
  have pages := Proof.conjLeft (Proof.conjLeft store)
  have moved := Joint.advance checks x (lengthTwo k) current
  have base := Joint.book moved
  have archive := Proof.conjIntro (Proof.conjLeft (Joint.guard moved))
    (Proof.conjIntro (Proof.conjLeft (Joint.sound moved)) (State.saved base))
  have h := (safetyFamily A).through budget (safetyStart A x k ar archive old) (withinSelf _)
  exact .conjIntro (completeStore A x k budget ar pages old)
    (closeChecks A (finalBoard _ _ _) base (.conjRight h))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
