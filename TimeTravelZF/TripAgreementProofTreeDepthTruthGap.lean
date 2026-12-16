import TimeTravelZF.TripAgreementProofTreeDepthTruthOpen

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

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

def sumValue (w k : Term n) (a : Num) :
    Proof Δ (.eq (value (Env.extended true w k)
      (.add (subTerm nextVar a) (.succ (.var 0)))) (plus (value w a) (.unary .succ k))) :=
  (addValue _ _ _).eqTrans (mapTwo .add (shiftValue w k a) (nextValue w k))

def makeGap {a b : Num} (lt : Proof Δ (holds w (val (form (.lt a b))))) :
    let k := Calc.difference w (val (num a)) (val (num b))
    Proof Δ (witnessed w (val (form (Aux.gap a b))) (Calc.witness k)) := by
  have bound := readLt (change (closeLt w a b) lt)
  let k := Calc.difference w (val (num a)) (val (num b))
  exact introduce (leftField 4 k Calc.unit) (equation ((sumValue w k a).eqTrans
    ((toUpper bound).eqTrans (shiftValue w k b).symmEq)))

def readGap {a b : Num} (h : Proof Δ (witnessed w (val (form (Aux.gap a b))) x)) :
    Proof Δ (holds w (val (form (.lt a b)))) := by
  let k := lhs x
  let v := Env.extended true w k
  let t : Num := .add (subTerm nextVar a) (.succ (.var 0))
  have eq := readEq (change (closeEq v t (subTerm nextVar b))
    (eliminate (A := .numEq t (subTerm nextVar b)) h))
  have sum := (sumValue w k a).symmEq.eqTrans (eq.eqTrans (shiftValue w k b))
  exact less (fitOfGap ((succAdd (value w a) k).eqTrans ((addSucc _ _).symmEq.eqTrans sum)))

def roundTrip {a b : Num} (lt : Proof Δ (holds w (val (form (.lt a b))))) :
    let k := Calc.difference w (val (num a)) (val (num b))
    Proof Δ (.conj (witnessed w (val (form (Aux.gap a b))) (Calc.witness k))
      (holds w (val (form (.lt a b))))) :=
  .conjIntro (makeGap lt) (readGap (makeGap lt))
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
