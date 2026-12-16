import TimeTravelZF.TripAgreementProofTreeDepthDraw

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

open Cert.Vault (fieldsAt supplies graphRead)
namespace Row

def tail (x : Term n) := tl (tl x)
def chain (x : Term n) := tagTerm 1 (tail x)

def headSlot (t : Term n) : Proof Δ (.eq (Env.get t .zero) (hd t)) := by
  refine Env.onList t ?_ ?_
  · have e : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    exact (Env.atSuffix ((dropZero _).eqTrans e)).eqTrans
      ((mapOne .leftCode ((mapOne .pred e).eqTrans predZero)).eqTrans leftZero).symmEq
  · have e := PairRange.nonempty (Δ := nonzeroTerm t :: Δ) (x := t) (branchAssumption _)
    exact Env.atCons ((dropZero _).eqTrans e.symmEq)

def tailLive (ok : Proof Δ (Env.live d t)) : Proof Δ (Env.live d (tl t)) := by
  refine Env.onList t ?_ ?_
  · have e : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    have base := (PairRange.low (Δ := .eq t .zero :: Δ) (withinSelf .zero)).eqTrans
      ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
    have blank := (mapOne .rightCode ((mapOne .pred e).eqTrans
      (predZero.eqTrans base.symmEq))).eqTrans (pairFields.right _ _)
    exact Env.liveMap (blank.eqTrans e.symmEq) (PRA.under _ ok)
  · have e := PairRange.nonempty (Δ := nonzeroTerm t :: Δ) (x := t) (branchAssumption _)
    exact extendBound (Env.liveMap e (PRA.under _ ok)) (incBound (Env.tailBound _ _))

def suffix (k x : Term n) :=
  Term.binary Lists.drop (.unary .pred (.binary .sub (size (tail x)) k)) (tail x)

def selected (k x : Term n) := hd (suffix k x)

def suffixLive (k : Term n) (ok : Proof Δ (Env.live d (tl x))) :
    Proof Δ (Env.live d (suffix k x)) :=
  extendBound (tailLive ok) (incBound (Env.suffixBound _ _))

def selectedBound (k : Term n) (ok : Proof Δ (Env.live d (tl x))) :
    Proof Δ (validAt d (selected k x)) :=
  replaceBound (.refl _) (mapOne .succ (headSlot _)) (Env.everyIndex (suffixLive k ok) .zero)

def retained (k x : Term n) := push (hd (tl x)) (suffix k x)

def retainedLive (k : Term n) (ok : Proof Δ (Env.live d (tl x))) :
    Proof Δ (Env.live d (retained k x)) :=
  Env.extend (replaceBound (.refl _) (mapOne .succ (headSlot _)) (Env.everyIndex ok .zero))
    (suffixLive k ok)
end Row
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
