import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularWrite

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

namespace Seal.Regular
open TriggerDraw

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

open Minimum.Reply (front)

def overlapEvidence
    (old : Proof Δ (Snapshot.holds N s labels tape p log stack trees w (push f ctx) (push x xs)
      ann refs ms (push c cs)))
    (shape : Proof Δ (.eq f question))
    (objects : Proof Δ (.eq (Env.obj w) (push a (push y .zero)))) :
    Evidence Δ labels tape s (lhs x) a (lhs (rhs x)) := by
  have head := Context.take (Inputs.change (shape.eqTrans questionEq) (.refl _) (.refl _)
    (front (Store.current (Proof.conjLeft old))))
  have active := Proof.conjRight old
  have now := Proof.conjLeft (Proof.conjLeft active)
  have joint := Proof.conjLeft now
  have safe := front (Proof.conjRight (Joint.guard joint))
  have sound := front (Proof.conjRight (Joint.sound joint))
  have ledger := front (Ledger.State.active (Joint.book joint))
  have phys := front (Physical.State.active (.conjLeft (.conjRight now)))
  have recd := front (Seal.State.active (.conjLeft (.conjRight (.conjLeft active))))
  have geo := front (Geometry.State.active (.conjRight (.conjRight active)))
  have root : Entry Δ labels tape N p s log (Context.owner c) (tagTerm 10 matrix) x c :=
    ⟨.conjIntro (.conjIntro (.conjLeft head)
      (.conjIntro ((Inspect.testEq _ _ _ _).symmEq.eqTrans safe)
        (.conjIntro ((Deep.testEq _ _ _).symmEq.eqTrans sound)
          ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans ledger))))
      ((Physical.testEq _ _ _ _).symmEq.eqTrans phys),
      (Tree.testEq _ _ _ _ _ _ _).symmEq.eqTrans recd,
      (Geometry.testEq _ _ _ _ _).symmEq.eqTrans geo⟩
  exact root.overlap ((Proof.conjLeft (Proof.conjRight head)).symmEq.eqTrans objects)

def repsAt (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    Proof Δ (.eq (Env.obj (Mixed.frameFor t))
      (push (Facts.pt (Annotation.frame t) .zero) (push (Gate.secondRep (Annotation.frame t)) .zero))) := by
  have eq : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ zero
  have pairEq := Proof.conjLeft (Env.unpack (Proof.conjLeft (Proof.conjRight (checkedRow row))))
  exact (mapOne .leftCode (mapOne bindings eq)).eqTrans (pairEq.eqTrans
    (mapTwo .nodeCode (Row.headSlot _).symmEq (.refl _)))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
