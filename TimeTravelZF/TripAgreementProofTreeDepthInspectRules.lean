import TimeTravelZF.TripAgreementProofTreeDepthInspect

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

namespace Atomic

def other {q : Nat} (a : q ≠ 1) (b : q ≠ 3) (c : q ≠ 4) (d : q ≠ 5) :
    Proof Δ (safe s (tagTerm q f) x) :=
  .conjIntro (inactive a) (.conjIntro (inactive b) (.conjIntro (inactive c) (inactive d)))

def ofBank (h : Proof Δ (Bank.safe s x)) : Proof Δ (safe s (tagTerm 4 f) x) :=
  .conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ h)) (inactive (by decide))))

def ofRow (h : Proof Δ (Row.slots (count s) x)) : Proof Δ (safe s (tagTerm 5 f) x) :=
  .conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h))))

def ofRoof (h : Proof Δ (Row.slots (count s) x)) : Proof Δ (safe s (tagTerm 3 f) x) :=
  .conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _ h))
    (.conjIntro (inactive (by decide)) (inactive (by decide))))

def ofMember (h : Proof Δ (Row.slots (count s) x)) : Proof Δ (safe s (tagTerm 1 f) x) :=
  .conjIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ h))))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))

def ofSeal {q : Nat} (ne : q ≠ 1) : Proof Δ (safe s (tagTerm 1 f) (tagTerm q x)) :=
  .conjIntro (.impIntro (inactive ne))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))
end Atomic

namespace Inspect
def leaf {q : Nat} (lt : q < 9) (h : Proof Δ (Atomic.safe s (tagTerm q f) x)) :
    Proof Δ (ok s (node (header (tagTerm q f) x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def combine (l : Proof Δ (ok s a)) (r : Proof Δ (ok s b)) :
    Proof Δ (ok s (node (header (tagTerm 9 f) x y z) a b)) :=
  make _ _ (.conjIntro (Atomic.other (by decide) (by decide) (by decide) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def object (l : Proof Δ (ok s a)) :
    Proof Δ (ok s (node (header (tagTerm 10 f) x y z) a b)) :=
  make _ _ (.conjIntro (Atomic.other (by decide) (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ l)) (inactive (by decide)))))

def number (l : Proof Δ (ok s a)) :
    Proof Δ (ok s (node (header (tagTerm 11 f) x y z) a b)) :=
  make _ _ (.conjIntro (Atomic.other (by decide) (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ l)))))

def split (tree : Proof Δ (valid N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (.conj (ok s (lhs c)) (ok s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (read tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (valid N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (ok s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (read tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (valid N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (ok s c)) :
    Proof Δ (ok s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (read tree h)))) (headEq _ _)
end Inspect
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
