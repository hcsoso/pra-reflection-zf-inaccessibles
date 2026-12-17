import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRows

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

def castReady (eq : Proof Δ (.eq y x))
    (old : Proof Δ (ObjectWalk.Nested.ready s u a v h x z)) :
    Proof Δ (ObjectWalk.Nested.ready s u a v h y z) := by
  have rows := Proof.conjLeft old
  have e := mapTwo .pairCode (.refl (Rows.positions s u a v))
    (mapTwo .pairCode (.refl h) (mapTwo .pairCode eq (.refl z)))
  exact .conjIntro (.conjIntro ((mapOne Lists.size eq).eqTrans (.conjLeft rows))
    (.conjIntro (.conjLeft (.conjRight rows))
      ((mapTwo (Inputs.check (Inputs.inspect ObjectWalk.Nested.test)) (.refl _) e).eqTrans
        (.conjRight (.conjRight rows)))))
    ((Proof.conjRight old).eqTrans (mapTwo (Lists.transform (.proj 1)) eq.symmEq (.refl .one)))

def indexWidth (src : Support.Evidence Δ N s q k b u) :
    Proof Δ (.eq (width (Annotation.page (indexNote N q k u))) (shift q)) := by
  have e := Proof.refl (Δ := Δ) (indexNote N q k u)
  have page := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))))
  exact (mapOne Lists.size (mapOne .leftCode page)).eqTrans (src.width.eqTrans (twoEq _).symmEq)

def copiedEnv (q h x : Term n) :=
  Env.packed .one .zero .zero (pair (push (plus (shift q) x) (push q h)) .zero)

def middleInvariant (src : Support.Evidence Δ N s q k b u)
    (board : Proof Δ (Color.Checked.state s)) (early : Proof Δ (Env.live q h))
    (nums : Proof Δ (.eq (Env.nums y) .zero))
    (joint : Proof Δ (ObjectWalk.Joint.valid f f s (push i (push q h)) (Env.obj y)))
    (proof : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (invariantAt N p s log (tagTerm 10 (targetJoin a (targetJoin f d)))
      (indexNote N q k u) (push .zero (push q h)) (copiedEnv q h i) (push i (push q h)) y f f x c) := by
  have env := Env.unpack (Proof.refl (Δ := Δ) (copiedEnv q h i))
  have eq := (Proof.conjLeft env).eqTrans (mapTwo .nodeCode
    (mapTwo .add (indexWidth src).symmEq (.refl _)) (.refl _))
  have ready := castReady eq (openedRows i src board early)
  exact .conjIntro (.conjIntro proof (.conjIntro ready joint))
    (.conjIntro (middleRank _ _ _) (.conjIntro (Links.formulaEq (.refl _))
      (mapTwo (Library.Partial.Walk.run true) (.refl _) (nums.eqTrans (Proof.conjRight env).symmEq))))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
