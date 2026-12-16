import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTree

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

namespace Seal
variable {tape bound e yes : Term n}

namespace Tree

def terminal (stop : Proof Δ (Cert.terminalTag f)) (h : Proof Δ (Seal.entry labels tape bound s y f x)) :
    Proof Δ (ok labels tape bound s (node (header f x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro
    (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
    (.conjIntro
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq))))))

def leaf {q : Nat} (lt : q < 9) (h : Proof Δ (Seal.entry labels tape bound s y (tagTerm q f) x)) :
    Proof Δ (ok labels tape bound s (node (header (tagTerm q f) x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def combine (l : Proof Δ (ok labels tape bound s a)) (r : Proof Δ (ok labels tape bound s b)) :
    Proof Δ (ok labels tape bound s (node (header (tagTerm 9 f) x y z) a b)) :=
  make _ _ (.conjIntro (inactive (j := 1) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def object (l : Proof Δ (ok labels tape bound s a)) :
    Proof Δ (ok labels tape bound s (node (header (tagTerm 10 f) x y z) a b)) :=
  make _ _ (.conjIntro (inactive (j := 1) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ l)) (inactive (by decide)))))

def number (l : Proof Δ (ok labels tape bound s a)) :
    Proof Δ (ok labels tape bound s (node (header (tagTerm 11 f) x y z) a b)) :=
  make _ _ (.conjIntro (inactive (j := 1) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ l)))))

def split (tree : Proof Δ (valid N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (ok labels tape bound s c)) :
    Proof Δ (.conj (ok labels tape bound s (lhs c)) (ok labels tape bound s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (read tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (valid N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (ok labels tape bound s c)) :
    Proof Δ (ok labels tape bound s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (read tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (valid N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (ok labels tape bound s c)) :
    Proof Δ (ok labels tape bound s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (read tree h)))) (headEq _ _)


def insertionRead (tree : Proof Δ (valid N p s log y (tagTerm 1 f) x c))
    (h : Proof Δ (ok labels tape bound s c))
    (tag : Proof Δ (tagged labels s (Facts.pt y (rhs (tagTerm 1 f))) (Support.Check.Origin.label a xs))) :
    Proof Δ (Seal.check s tape bound (Facts.pt y (lhs (tagTerm 1 f))) (Facts.pt y (rhs (tagTerm 1 f))) x) :=
  .impElim (.impElim (.impElim (.conjLeft (read tree h)) (headEq _ _)) (.conjLeft tag))
    ((headEqOf (Inputs.value (.conjRight tag))).eqTrans (headEq _ _))

def insertionLeaf (h : Proof Δ (Seal.check s tape bound (Facts.pt y (lhs (tagTerm 1 f)))
    (Facts.pt y (rhs (tagTerm 1 f))) x)) :
    Proof Δ (ok labels tape bound s (node (header (tagTerm 1 f) x y z) .zero .zero)) :=
  leaf (by decide) (.impIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ (PRA.under _ h))))))


/-- In particular the old unrestricted tag-zero payload is impossible. -/
def rejectWrongTag {q : Nat} (ne : q ≠ 5)
    (tree : Proof Δ (valid N p s log y (tagTerm 1 f) (tagTerm q e) c))
    (tag : Proof Δ (tagged labels s (Facts.pt y (rhs (tagTerm 1 f))) (Support.Check.Origin.label a xs))) :
    Proof Δ (ok labels tape bound s c).neg := by
  let A := ok labels tape bound s c
  have check := insertionRead (PRA.under A tree) (branchAssumption A) (PRA.under A tag)
  have head := headEqOf (Proof.conjLeft check)
  exact .impIntro (.impElim (Anchor.distinct q 5 ne)
    ((headEq _ _).symmEq.eqTrans (head.eqTrans (headEq _ _))))

end Tree
end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
