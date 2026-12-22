import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectEndpoints
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

namespace Shifts
open Arity.Rename (rn env)
open Walk (Mode)
variable {k h u i j : Term n} {f : Program 2}

open TreeScan (incBound fitOfGap)
def act (d k x : Term n) := Term.ternary (underBinders instantiateIndex) x d k
def actIn (k : Term n) (h : Proof Δ (Internal.lower d (.unary .succ x))) :
    Proof Δ (.eq (act d k x) x) := by
  let v := Scan.inputs x d k
  exact takeSucc _ _ _ v ((binaryComp .sub _ _ v (.equation (.proj 1 v))
    (.equation (.proj 0 v))).eqTrans (posDiff h)) (.equation (.proj 0 v))

def actOut (k : Term n) (h : Proof Δ (Internal.lower x d)) :
    Proof Δ (.eq (act d k x) (.binary .add d (.binary instantiateIndex (.binary .sub x d) k))) := by
  let v := Scan.inputs x d k
  have t : Proof Δ (.eq (.app (.proj 1) v) d) := .equation (.proj 1 v)
  have f : Proof Δ (.eq (.app (.proj 0) v) x) := .equation (.proj 0 v)
  have e := (binaryComp .sub _ _ v t f).eqTrans ((mapTwo .sub (.refl d) h.symmEq).eqTrans (subBound _ _))
  exact takeZero _ _ _ v e (binaryComp .add _ _ v t (binaryComp instantiateIndex _ _ v
    (binaryComp .sub _ _ v f t) (.equation (.proj 2 v))))

def actSame (d k : Term n) : Proof Δ (.eq (act d k d) (.binary .add d k)) := by
  let v := slots (.binary .sub d d) k
  have h := Numerics.Eval.Closed.self (Δ := Δ) d
  exact (actOut k (withinSelf d)).eqTrans (mapTwo .add (.refl d)
    (takeZero _ _ _ v ((Proof.equation (.proj 0 v)).eqTrans h) (.equation (.proj 1 v))))

def actNext (k : Term n) (h : Proof Δ (Internal.lower x d)) :
    Proof Δ (.eq (act d k (.unary .succ x)) x) := by
  let v := slots (.binary .sub (.unary .succ x) d) k
  have e := (posDiff (incBound h)).eqTrans (mapOne .succ (subBoth _ _))
  have p := (Proof.equation (.proj 0 v)).eqTrans e
  exact (actOut k (withinPrev (incBound h))).eqTrans ((mapTwo .add (.refl d)
    (takeSucc _ _ _ v p ((unaryComp .pred _ v p).eqTrans (predSucc _)))).eqTrans h)

def cancel (d k x : Term n) :
    Proof Δ (.eq (act d k (bump (.unary .succ d) (.unary .succ k) x)) (bump d k x)) := by
  refine casesOf (P := Internal.lower x d) (Q := upper x d) (Internal.compare _ _) ?_ ?_
  · let A := Internal.lower x d
    have l : Proof (A :: Δ) A := assumeEq
    refine casesOf (P := Internal.lower d x) (Q := upper d x) (Internal.compare _ _) ?_ ?_
    · have r : Proof (Internal.lower d x :: A :: Δ) (Internal.lower d x) := assumeEq
      have e := PairRange.antisymm (PRA.under _ l) r
      have a := (bumpIn (.unary .succ k) (incBound r)).eqTrans e
      exact (mapThree (underBinders instantiateIndex) a (.refl _) (.refl _)).eqTrans
        ((actSame d k).eqTrans ((mapTwo .add e.symmEq (.refl _)).eqTrans (bumpOut _ (PRA.under _ l)).symmEq))
    · have r : Proof (upper d x :: A :: Δ) (upper d x) := assumeEq
      have a := (bumpOut (.unary .succ k) (PairRange.strictBound r)).eqTrans (addSucc _ _)
      have b := extendBound (fitOfGap (.refl (.binary .add x k))) (PRA.under (upper d x) l)
      exact (mapThree (underBinders instantiateIndex) a (.refl _) (.refl _)).eqTrans
        ((actNext k b).eqTrans (bumpOut _ (PRA.under _ l)).symmEq)
  · have r : Proof (upper x d :: Δ) (upper x d) := assumeEq
    have q := PairRange.strictBound r
    have a := bumpIn (.unary .succ k) (incBound (withinPrev q))
    exact (mapThree (underBinders instantiateIndex) a (.refl _) (.refl _)).eqTrans
      ((actIn k q).eqTrans (bumpIn k q).symmEq)
end Shifts

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
