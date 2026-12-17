import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularExtract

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

open Minimum.Build (changeTest)

def Rows.change (e : Proof Δ (.eq s t)) (old : Rows Δ labels tape N p s log w ctx xs ann refs ms cs) :
    Rows Δ labels tape N p t log w ctx xs ann refs ms cs := by
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode e (Proof.refl log)))
  have track := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode e (Proof.refl (pair log (pair w (Env.obj w))))))
  have cfg := mapTwo .pairCode (Proof.refl labels) e
  exact ⟨.conjIntro (changeTest track (.conjLeft old.packets)) (.conjRight old.packets),
    changeTest (mapTwo .pairCode base (.refl _)) old.context,old.linked,changeTest e old.safety,
    old.arithmetic,changeTest cfg old.ledger,changeTest e old.physical,
    changeTest (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) e)) old.records,
    changeTest cfg old.geometry⟩

def pinHistory (g s y : Term n) :=
  push (Birth.action y .one) (history g (Anchor.index s g) (remainingPads s))

def anchorEq (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (Anchor.index (pinned N g s y) (pinHistory g s y)) (Anchor.index s g)) := by
  have path := Proof.conjLeft (Proof.conjRight (padding ok pos))
  exact (Anchor.readAt (Anchor.drawWidth N y .one (.conjLeft (.conjRight (.conjLeft path))))).eqTrans
    (.conjRight path)

def viewEq (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    let b := pinned N g s y
    let h := pinHistory g s y
    Proof Δ (.eq (view (Exit.dst N b h) (Exit.page N b h)) (view (offered N g s y) (sheet N g s y))) := by
  have e := anchorEq y ok pos
  have prepare := mapThree Code.prepare (Proof.refl N) (Proof.refl (pinned N g s y))
    (mapTwo .pairCode e (Proof.refl (.numeral 2)))
  have ins := mapThree Draw.insertRun (Proof.refl (.numeral 2)) (mapTwo .pairCode prepare e) (Proof.refl N)
  have first := mapThree Draw.roofRun (Proof.refl .zero) ins (Proof.refl N)
  have final := mapThree Draw.roofRun (Proof.refl (.numeral 2)) ins (Proof.refl N)
  exact mapTwo .pairCode (mapOne .leftCode final)
    (mapOne .rightCode (mapThree Program.birth (.refl _) first (.refl _)))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
