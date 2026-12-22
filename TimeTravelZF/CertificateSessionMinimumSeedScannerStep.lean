import TimeTravelZF.CertificateSessionMinimumSeedScannerHole
import TimeTravelZF.CertificatePathCongruence
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open ClaimCode.Path (vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil fst snd)
open Walk (Action)
variable {p t u r : Term n}

open Template (Row pairMove)
variable {g₀ : Term n}

def patternAt (x a b p r : Term n) := equals (Walk.raised 1 x) (appCode a b (hole p r))

def plugIn (ok : Proof Δ (expression w x)) (a b : Term n)
    (h : Proof Δ (fits w t (cat p (cons t r)) (hole p r))) :
    Proof Δ (.eq (instanceOf (patternAt x a b p r) t) (equals x (appCode a b (cat p (cons t r))))) := by
  have l := (ClaimCode.Path.Fusion.cancel t (withinSelf .zero) ok).eqTrans (Walk.raisedZero _)
  have v := (Action.application (.inst t) a b (hole p r) .zero).eqTrans (appMove _ _ h.conjRight)
  exact (Action.instanceEq _ _).eqTrans ((Action.atom _ _ _ _).eqTrans (pairMove 1 l v))

def stepRow (ctx : Proof Δ (envOk w g₀)) (ok : Proof Δ (expression w x))
    (sym : Proof Δ (symbolOk a b)) (l : Proof Δ (argsOk w (cat p (cons t r)) a))
    (q : Proof Δ (argsOk w (cat p (cons u r)) a))
    (eq : Row Δ w g₀ (equals t u))
    (src : Row Δ w g₀ (equals x (appCode a b (cat p (cons t r))))) :
    Row Δ w g₀ (equals x (appCode a b (cat p (cons u r)))) := by
  have h := fitHole (w := w) (t := t) (p := p) (r := r) (liveEq l.symmEq (.succNotZero _))
  have k := fitHole (w := w) (t := u) (p := p) (r := r) (liveEq q.symmEq (.succNotZero _))
  have pat : Proof Δ (well (.unary .succ w) (patternAt x a b p r)) :=
    equalsOk (lifted ok) (applicationOk sym (h.conjLeft.eqTrans l))
  have left := plugIn ok a b h
  have right := plugIn ok a b k
  have prev := src.check.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) left.symmEq))
  have chk := replaceRow ctx pat (Translation.moveWell right (equalsOk ok (applicationOk sym q))) eq.check prev
  exact ⟨_,chk.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) right))⟩
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
