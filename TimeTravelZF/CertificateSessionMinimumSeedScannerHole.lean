import TimeTravelZF.CertificateSessionMinimumSeedScannerVector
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

def hole (p r : Term n) :=
  cat (ClaimCode.Path.vector .one p) (cons (reference .zero) (ClaimCode.Path.vector .one r))

def bare (h : Proof Δ (nonzeroTerm (count (cons t r) w))) :
    Proof Δ (fits w t (cons t r) (cons (reference .zero) (ClaimCode.Path.vector .one r))) := by
  have a := liveEq (listEq _ _ _) h
  have l := needOne a
  have v := listTail a
  have low : Proof Δ (lower (.unary .succ w) .one) :=
    withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w)))
  exact prepend l (variableOk low) ((Walk.substVar 0 0 t).eqTrans (Walk.raisedZero t)) v (vectorOk t v)

def holeLaw : TreeScan.Travel.Law where
  claim p w u :=
    let ts := cat p (cons (fst u) (snd u))
    .imp (nonzeroTerm (count ts w)) (fits w (fst u) ts (hole p (snd u)))
  free _ _ _ := .imp (.imp (.eq _ _) .falsum) (.conj (.eq _ _) (.eq _ _))
  subst := by
    intros
    simp only [Formula.subst,nonzeroTerm,Formula.neg,fits,count,counted,ClaimCode.Path.vector,
      Action.vector,Walk.right,Action.mode,Walk.parameter,Walk.value,cat,hole,cons,reference,fst,snd,
      Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,Term.subst_zero]

def holeRules : holeLaw.Rules where
  nil w u := by
    refine .impIntro (moving (catNil _) ((mapTwo Lists.append (vectorNil .one) (.refl _)).eqTrans
      (catNil _)) (bare ?_))
    exact liveEq (moveCount _ (catNil _)) (.logical (.premise .zero))
  cons := by
    intro j Γ x p w u ih
    let ts := cons (fst u) (snd u)
    let H := nonzeroTerm (count (cat (cons x p) ts) w)
    have h := liveEq (moveCount w (catCons (Δ := H :: Γ) x p ts)) (.logical (.premise .zero))
    have next := (PRA.under H ih).impElim (listTail (liveEq (listEq _ _ _) h))
    exact .impIntro (moving (catCons _ _ _) ((mapTwo Lists.append (vectorCons _ _ _) (.refl _)).eqTrans
      (catCons _ _ _)) (keep h next))

def fitHole (h : Proof Δ (nonzeroTerm (count (cat p (cons t r)) w))) :
    Proof Δ (fits w t (cat p (cons t r)) (hole p r)) := by
  have l := pairFields.left (Γ := Δ) t r
  have q := pairFields.right (Γ := Δ) t r
  have e := mapTwo Lists.append (.refl p) (mapTwo .nodeCode l q)
  have a := (holeLaw.prove holeRules p w (TreeScan.Travel.pair t r)).impElim (liveEq (moveCount w e).symmEq h)
  have v := mapTwo Lists.append (.refl (ClaimCode.Path.vector .one p))
    (mapTwo .nodeCode (.refl (reference .zero)) (mapTwo ClaimCode.Path.listLift (.refl .one) q))
  have b := moving e.symmEq v.symmEq a
  exact .conjIntro b.conjLeft ((mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step)
    (.refl _) (.refl .zero) l.symmEq)).eqTrans b.conjRight)
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
