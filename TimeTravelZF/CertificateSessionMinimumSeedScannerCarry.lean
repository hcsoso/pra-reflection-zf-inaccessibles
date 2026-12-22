import TimeTravelZF.CertificateSessionMinimumSeedScannerStep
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

open TreeScan.Travel (snoc snocNil snocCons pair size)


def rotateLaw : TreeScan.Travel.Law where
  claim p t r := .eq (cat (snoc p t) r) (cat p (cons t r))
  free _ _ _ := .eq _ _
  subst := by
    intros
    simp only [Formula.subst,cat,snoc,TreeScan.push,cons,Term.subst_binary,Term.subst_zero]

def rotateRules : rotateLaw.Rules where
  nil t r := (mapTwo Lists.append (snocNil t) (.refl r)).eqTrans
    ((catCons _ _ _).eqTrans ((mapTwo .nodeCode (.refl _) (catNil r)).eqTrans (catNil _).symmEq))
  cons x p t r ih := (mapTwo Lists.append (snocCons x p t) (.refl r)).eqTrans
    ((catCons _ _ _).eqTrans ((mapTwo .nodeCode (.refl _) ih).eqTrans (catCons _ _ _).symmEq))

def rotate (p t r : Term n) : Proof Δ (.eq (cat (snoc p t) r) (cat p (cons t r))) :=
  rotateLaw.prove rotateRules p t r

def carryLaw : TreeScan.Travel.Law where
  claim p w u := .imp (.eq (count (fst u) w) (count (snd u) w))
    (.eq (count (cat p (fst u)) w) (count (cat p (snd u)) w))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [Formula.subst,cat,count,counted,fst,snd,Term.subst_binary,Term.subst_unary]

def carryRules : carryLaw.Rules where
  nil w u := .impIntro ((moveCount _ (catNil _)).eqTrans
    (assumeEq.eqTrans (moveCount _ (catNil _).symmEq)))
  cons := by
    intro j Γ x p w u ih
    let H := Formula.eq (count (fst u) w) (count (snd u) w)
    have e := (PRA.under H ih).impElim assumeEq
    exact .impIntro ((moveCount _ (catCons _ _ _)).eqTrans ((listEq _ _ _).eqTrans
      ((mapThree .ifZero (.refl _) (mapThree .ifZero (.refl _)
        (mapThree .ifZero e (.refl _) (mapOne .succ e)) (.refl _)) (.refl _)).eqTrans
      ((listEq _ _ _).symmEq.eqTrans (moveCount _ (catCons _ _ _).symmEq)))))

def carry (p : Term n) (e : Proof Δ (.eq (count x w) (count y w))) :
    Proof Δ (.eq (count (cat p x) w) (count (cat p y) w)) := by
  have l := pairFields.left (Γ := Δ) x y
  have q := pairFields.right (Γ := Δ) x y
  have h := (carryLaw.prove carryRules p w (pair x y)).impElim
    ((moveCount w l).eqTrans (e.eqTrans (moveCount w q.symmEq)))
  exact (moveCount w (mapTwo Lists.append (.refl p) l.symmEq)).eqTrans
    (h.eqTrans (moveCount w (mapTwo Lists.append (.refl p) q)))

def tailLaw : TreeScan.Travel.Law where
  claim p w x := .conj (lower (cat p x) x)
    (.imp (nonzeroTerm (count (cat p x) w)) (nonzeroTerm (count x w)))
  free _ _ _ := .conj (.eq _ _) (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum))
  subst := by
    intros
    simp only [Formula.subst,cat,count,counted,lower,nonzeroTerm,Formula.neg,Term.subst_binary,
      Term.subst_unary,Term.subst_zero]

def tailRules : tailLaw.Rules where
  nil _ x := .conjIntro (TreeScan.replaceBound (catNil x).symmEq (.refl _) (withinSelf x))
    (.impIntro (liveEq (moveCount _ (catNil _)) (.logical (.premise .zero))))
  cons := by
    intro j Γ y p w x ih
    let H := nonzeroTerm (count (cat (cons y p) x) w)
    have h := liveEq (moveCount w (catCons (Δ := H :: Γ) y p x)) (.logical (.premise .zero))
    exact .conjIntro (TreeScan.replaceBound (catCons _ _ _).symmEq (.refl _)
      (TreeScan.extendBound (withinPrev (rightBound _ _)) ih.conjLeft))
      (.impIntro ((PRA.under H ih.conjRight).impElim (listTail (liveEq (listEq _ _ _) h))))
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
