import TimeTravelZF.CertificateSessionMinimumSeedScannerImage
import TimeTravelZF.CertificatePathActionCancel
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

open ClaimCode.Path (vector vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil)
open Walk (Action)
variable {p t u r : Term n}

def fits (w t x y : Term n) :=
  Formula.conj (.eq (count y (.unary .succ w)) (count x w))
    (.eq (Action.vector (.inst t) .zero y) x)

def lifted (h : Proof Δ (expression w x)) :
    Proof Δ (expression (.unary .succ w) (Walk.raised 1 x)) :=
  (mapTwo Expression.valid (.refl _) ((addSucc w .zero).eqTrans (mapOne .succ (addZero w))).symmEq).eqTrans
    (Instancing.raiseOk x .one h)

def moving (e : Proof Δ (.eq x a)) (f : Proof Δ (.eq y b)) (h : Proof Δ (fits w t a b)) :
    Proof Δ (fits w t x y) :=
  .conjIntro ((moveCount _ f).eqTrans (h.conjLeft.eqTrans (moveCount _ e.symmEq)))
    ((vectorMove _ _ f).eqTrans (h.conjRight.eqTrans e.symmEq))

def prepend (u : Proof Δ (expression w x)) (v : Proof Δ (expression (.unary .succ w) z))
    (e : Proof Δ (.eq (Action.term (.inst t) .zero z) x))
    (ok : Proof Δ (nonzeroTerm (count y w))) (h : Proof Δ (fits w t y b)) :
    Proof Δ (fits w t (cons x y) (cons z b)) :=
  .conjIntro ((Lifting.listSucc v (liveEq h.conjLeft.symmEq ok)).eqTrans
    ((mapOne .succ h.conjLeft).eqTrans (Lifting.listSucc u ok).symmEq))
    ((Action.link _ _ _ _).eqTrans (mapTwo .nodeCode e h.conjRight))

def keep (ok : Proof Δ (nonzeroTerm (count (cons x y) w))) (h : Proof Δ (fits w t y b)) :
    Proof Δ (fits w t (cons x y) (cons (Walk.raised 1 x) b)) := by
  have a := liveEq (listEq _ _ _) ok
  have e := needOne a
  exact prepend e (lifted e) ((ClaimCode.Path.Fusion.cancel t (withinSelf .zero) e).eqTrans
    (Walk.raisedZero _)) (listTail a) h

def fitLaw : TreeScan.Travel.Law where
  claim x w t := .imp (nonzeroTerm (count x w)) (fits w t x (ClaimCode.Path.vector .one x))
  free _ _ _ := .imp (.imp (.eq _ _) .falsum) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [Formula.subst,nonzeroTerm,Formula.neg,fits,count,counted,ClaimCode.Path.vector,Action.vector,Walk.right,Action.mode,Walk.parameter,Walk.value,
      Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,Term.subst_zero]

def fitRules : fitLaw.Rules where
  nil w t := .impIntro (moving (.refl _) (vectorNil .one) (.conjIntro
    ((nilArgs _).eqTrans (nilArgs _).symmEq) (Action.empty _ _)))
  cons x y w t ih := by
    let H := nonzeroTerm (count (cons x y) w)
    refine .impIntro (moving (.refl _) (vectorCons .one x y) (keep (.logical (.premise .zero)) ?_))
    exact (PRA.under H ih).impElim (listTail (liveEq (listEq _ _ _) (.logical (.premise .zero))))

def vectorOk (t : Term n) (h : Proof Δ (nonzeroTerm (count x w))) :
    Proof Δ (fits w t x (ClaimCode.Path.vector .one x)) :=
  (fitLaw.prove fitRules x w t).impElim h
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
