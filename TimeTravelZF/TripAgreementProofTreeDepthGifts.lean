import TimeTravelZF.TripAgreementProofTreeDepthBank
import TimeTravelZF.TripAgreementProofTreeDepthGraphCases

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


def pairProof (w f h x y l r : Term n) :=
  node (header (joinCode 9 f h) (evidencePair x y) w .zero) l r

def roofProof (w a b m : Term n) :=
  let y := plus m .one
  let v := Env.extended false w y
  let d := tagTerm 0 (.zero : Term n)
  let key := tagTerm 3 (.zero : Term n)
  let arg := tagTerm 1 (push y .zero)
  let paths := pairProof v (Multi.path a) (Multi.path b) d d
    (atom v (Multi.path a) d) (atom v (Multi.path b) d)
  let body := pairProof v key (joinCode 9 (Multi.path a) (Multi.path b)) arg (evidencePair d d)
    (atom v key arg) paths
  node (header (Multi.commonTarget a b) (Multi.commonArg m) w .zero) body .zero

def bankProof (w m : Term n) :=
  let y := plus m (.numeral 6)
  let row := push (plus m (.numeral 3)) (push (plus m (.numeral 4)) (push y .zero))
  node (header Fresh.banks (Multi.bankArg m) w .zero)
    (atom (Env.extended false w y) Fresh.bank (tagTerm 1 row)) .zero

def plain {q : Nat} (lt : q < 5) :
    Proof Δ (valid N p s log w (tagTerm q f) x (atom w (tagTerm q f) x)) :=
  leaf (positive (by omega)) (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega))))

def roofValid (N p s g log w a b : Term n) :
    Proof Δ (Context.usable N p (Reindex.board N g s) log w (Multi.commonTarget a b)
      (Multi.commonArg (count s)) (roofProof w a b (count s))) :=
  Context.useExact (packObject .zero .zero (roofSelf N s g)
    (combine .zero (plain (q := 3) (by decide))
      (combine .zero (plain (q := 2) (by decide)) (plain (q := 2) (by decide)))))

def bankValid (N p s g log w : Term n) :
    Proof Δ (Context.usable N p (Multi.bankBoard N s g) log w Fresh.banks
      (Multi.bankArg (count s)) (bankProof w (count s))) :=
  Context.useExact (packObject .zero .zero (bankSelf N s g) (plain (q := 4) (by decide)))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
