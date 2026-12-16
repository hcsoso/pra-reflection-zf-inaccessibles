import TimeTravelZF.TripAgreementProofTreeDepthDeepDraw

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
namespace Deep
open Context (usable)
open Cert (sent)

def inspectNode (h : Proof Δ (ok (node (header f x y z) a b))) :
    Proof Δ (check y f x (value a) (value b)) := by
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _).symmEq.eqTrans h)

def strictOfEntry {a : Num}
    (h : Proof Δ (Truth.entry (Env.extended true w k) (Row.below (val (num a))) Calc.unit)) :
    Proof Δ (Internal.lower (Truth.value w a) (.unary .succ k)) := by
  let v := Env.extended true w k
  have e : Builds Δ (form (.lt (.var 0) (subTerm nextVar a))) (Row.below (val (num a))) :=
    Encode.tag 7 (Encode.join (Encode.tag 0 Encode.zero) (Shift.quoted a).symmEq)
  have src := Truth.cast e.symmEq (.refl _) h
  have bound := Truth.readLt (Truth.change (Truth.closeLt v (.var 0) (subTerm nextVar a))
    (Proof.conjLeft src))
  have head := (Library.Eval.frameEq (Δ := Δ) v (.var 0)).eqTrans (Library.Eval.readHead w k)
  exact replaceBound (Truth.shiftValue w k a) (mapOne .succ head) bound

/-- The inequality is necessary already at the new proof tree,
before that tree is passed to any receiver. -/
def strictOfDown {a : Num}
    (h : Proof Δ (ok (Row.downTree w b (val (num a)) x))) :
    Proof Δ (Internal.lower (Truth.value w a) (.unary .succ (Row.level x))) := by
  have root := inspectNode h
  have pair := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight root))) (headEq _ _)
  have children := Proof.impElim (Proof.conjLeft (Proof.conjRight (inspectNode pair))) (headEq _ _)
  exact strictOfEntry (.conjLeft (inspectNode (.conjLeft children)))

def downCriterion (w b x : Term n) (a : Num) :
    let check := ok (Row.downTree w b (val (num a)) x)
    let lt := Internal.lower (Truth.value w a) (.unary .succ (Row.level x))
    Proof Δ (.conj (.imp check lt) (.imp lt check)) :=
  .conjIntro (.impIntro (strictOfDown assumeEq)) (.impIntro (readDown _ assumeEq))

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
