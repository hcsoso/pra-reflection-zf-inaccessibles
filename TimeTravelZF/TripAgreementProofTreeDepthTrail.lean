import TimeTravelZF.TripAgreementProofTreeDepthSupplyReturn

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

namespace Bank

def initialTrace (a : Term n) :
    Proof Δ (Env.live (.unary .succ (plus a .zero)) (trace a .zero)) :=
  Env.extend (withinSelf _) (Env.liveMap (trailZero _)
    (Env.emptyLive (incBound (fitOfGap (zeroAdd _)))))

def stepTrace (old : Proof Δ (Env.live (.unary .succ (plus a i)) (trace a i))) :
    Proof Δ (Env.live (.unary .succ (plus a (.unary .succ i))) (trace a (.unary .succ i))) :=
  Env.extend (withinSelf _) (Env.liveMap (trailNext i a)
    (replaceBound (mapOne .succ (addSucc a i).symmEq) (.refl _) (withinNext old)))

def traceLive (a k : Term n) :
    Proof Δ (Env.live (.unary .succ (plus a k)) (trace a k)) := by
  let b := Term.unary .succ (plus (rise a) (.var 0))
  let y := Term.unary .succ (Env.peak (trace (rise a) (.var 0)))
  let l := plus y (.binary .sub b y)
  have h : Proof Δ ((Formula.eq l b).instantiate k) := by
    refine eqInd l b k ?_ ?_
    · simp only [l,y,b,plus,trace,push,Env.peak,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_zero,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact initialTrace a
    · simp only [l,y,b,plus,trace,push,Env.peak,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_zero,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact stepTrace (a := rise a) (i := .var 0) assumeEq
  simpa only [l,y,b,plus,trace,push,Env.live,Env.peak,Internal.lower,Formula.instantiate,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary,dropRise,Term.subst,
    Fin.cases_zero] using h

def issuedSlots (N k : Term n) (ok : Proof Δ (safe s x)) :
    let d := count (output N s (base x) (.unary .succ k))
    let row := trace (count s) k
    Proof Δ (.conj (Row.slots d (tagTerm 1 (push (owner x) row))) (Row.slots d (tagTerm 1 row))) := by
  have live := Env.enlarge (traceLive (Δ := Δ) (count s) k) (topBound N s (base x) k)
  have last := outputBase N (base x) (.unary .succ k) (Proof.conjRight (Proof.conjRight ok))
  exact .conjIntro (Row.certify (Env.extend last live)) (Row.certify live)
end Bank
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
