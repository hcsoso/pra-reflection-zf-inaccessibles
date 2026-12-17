import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometry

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
namespace Seal.Geometry

def other {q : Nat} (a : q ≠ 1) (b : q ≠ 4) (c : q ≠ 5) :
    Proof Δ (entry labels s y (tagTerm q f) x) :=
  .conjIntro (inactive a) (.conjIntro (inactive b) (inactive c))

def terminal (stop : Proof Δ (Cert.terminalTag f)) (h : Proof Δ (entry labels s y f x)) :
    Proof Δ (ok labels s (node (header f x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro
    (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
    (.conjIntro
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq))))))

def leaf {q : Nat} (lt : q < 9) (h : Proof Δ (entry labels s y (tagTerm q f) x)) :
    Proof Δ (ok labels s (node (header (tagTerm q f) x y z) .zero .zero)) :=
  make _ _ (.conjIntro h (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def combine (l : Proof Δ (ok labels s a)) (r : Proof Δ (ok labels s b)) :
    Proof Δ (ok labels s (node (header (tagTerm 9 f) x y z) a b)) :=
  make _ _ (.conjIntro (other (by decide) (by decide) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def object (l : Proof Δ (ok labels s a)) :
    Proof Δ (ok labels s (node (header (tagTerm 10 f) x y z) a b)) :=
  make _ _ (.conjIntro (other (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ l)) (inactive (by decide)))))

def number (l : Proof Δ (ok labels s a)) :
    Proof Δ (ok labels s (node (header (tagTerm 11 f) x y z) a b)) :=
  make _ _ (.conjIntro (other (by decide) (by decide) (by decide))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ l)))))

def split (tree : Proof Δ (valid N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (ok labels s c)) :
    Proof Δ (.conj (ok labels s (lhs c)) (ok labels s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (read tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (valid N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (ok labels s c)) :
    Proof Δ (ok labels s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (read tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (valid N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (ok labels s c)) :
    Proof Δ (ok labels s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (read tree h)))) (headEq _ _)


def test : Program 2 :=
  (paramCourse step).apply₂ (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) (.proj 1)
def aligned (labels s ctx xs cs : Term n) := Inputs.aligned test (pair labels s) ctx xs cs

def testEq (labels s f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) (pair labels s)) (value labels s c)) := by
  let ts := Path.binaryArgs (pair f (pair x c)) (pair labels s)
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse step) _ _ ts (Path.Copy.R (Path.Copy.R a)) (.equation (.proj 1 ts))

def empty (labels s : Term n) : Proof Δ (aligned labels s .zero .zero .zero) := Inputs.initial _ _

def add (old : Proof Δ (aligned labels s ctx xs cs)) (h : Proof Δ (ok labels s c)) :
    Proof Δ (aligned labels s (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old ((testEq _ _ _ _ _).eqTrans h)

def keep (old : Proof Δ (aligned labels s ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (aligned labels s g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def select (old : Proof Δ (aligned labels s ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (ok labels s (pick ctx cs f)) :=
  (testEq _ _ _ _ _).symmEq.eqTrans (.conjRight (.conjRight (Inputs.select old hit)))


end Seal.Geometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
