import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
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
namespace Cursor
open Template (Row pairMove)
variable {g₀ : Term n}

def memory (s : Program 2) (w g₀ a b x : Term n) :=
  Term.unary (table s) (index w g₀ (tree a b x))

def Respect (f s : Program 2) :=
  ∀ {j : Nat} {Γ : List (Formula j)} {w g₀ x m : Term j},
    Proof Γ (Prefix.holds f (index w g₀ x) m) →
    Proof Γ (envOk w g₀) → Proof Γ (expression w x) →
    Proof Γ (Assembly.checked (.binary (scan s) x (pair w g₀)) w g₀ (equals (call w x) x))

def previous (ok : Respect f s) (h : Proof Δ (ready w g₀ a b x))
    (prior : Proof Δ (Prefix.below f (index w g₀ (tree a b x)) m))
    (lt : Proof Δ (lower (size x) (.unary .succ i))) (stateAt : Proof Δ (state i x)) :
    Proof Δ (evidence w g₀ a b x (memory s w g₀ a b x) i) := by
  let t := atHead (post i x)
  have split := splitPost lt stateAt
  have live := tailValid stateAt (appParts h.conjRight).conjRight
  have validHead := needOne (liveEq (listEq _ _ _) (liveEq (moveCount w split) live))
  have loc := (tailLaw.prove (Δ := Δ) tailRules (pre i x) w (post i x)).conjLeft
  have sub := TreeScan.replaceBound stateAt.conjLeft split loc
  have bd := TreeScan.extendBound (withinPrev (appBound a b x))
    (TreeScan.extendBound sub (leftBound _ _))
  have key := WidthScan.less (pair w g₀) bd
  have proof := ok (Prefix.get _ prior key) h.conjLeft validHead
  have read := (TreeScan.readBelow s (key.symmEq.eqTrans (addComm _ _))).eqTrans
    (readAt s t (pair w g₀)).symmEq
  exact (mapOne (course Base.proofStep) read).eqTrans proof

def input (f : Program 2) (w g₀ a b x m i : Term n) :=
  Formula.conj (ready w g₀ a b x) (.conj (Prefix.below f (index w g₀ (tree a b x)) m)
    (lower (size x) i))

def law (f s : Program 2) (w g₀ a b x m i : Term n) :=
  Formula.imp (input f w g₀ a b x m i) (.conj (state i x)
    (Assembly.checked (build w g₀ a b x (memory s w g₀ a b x) i) w g₀ (goal w a b x i)))

def initLaw (f s : Program 2) (w g₀ a b x m : Term n) : Proof Δ (law f s w g₀ a b x m .zero) := by
  let H := input f w g₀ a b x m .zero
  have h : Proof (H :: Δ) H := .logical (.premise .zero)
  exact .impIntro (.conjIntro (.conjIntro
    ((mapTwo Lists.append (preNil _) (suffixZero _)).eqTrans (catNil _))
    ((addZero _).eqTrans (mapOne Lists.size (suffixZero _)))) (base _ h.conjLeft))

def stepLaw (ok : Respect f s) (h : Proof Δ (law f s w g₀ a b x m i)) :
    Proof Δ (law f s w g₀ a b x m (.unary .succ i)) := by
  let H := input f w g₀ a b x m (.unary .succ i)
  have v : Proof (H :: Δ) H := .logical (.premise .zero)
  have lt := v.conjRight.conjRight
  have p := v.conjRight.conjLeft
  have old := (PRA.under H h).impElim (.conjIntro v.conjLeft (.conjIntro p (withinPrev lt)))
  have result := previous ok v.conjLeft p lt old.conjLeft
  exact .impIntro (.conjIntro (advance lt old.conjLeft) (move (.conjIntro v.conjLeft
    (.conjIntro old.conjLeft (.conjIntro lt (.conjIntro old.conjRight result))))))

theorem subLaw {l : Nat} (σ : Fin n → Term l) :
    (law f s w g₀ a b x m i).subst σ = law f s (w.subst σ) (g₀.subst σ)
      (a.subst σ) (b.subst σ) (x.subst σ) (m.subst σ) (i.subst σ) := by
  simp only [law,input,subReady,subState,subBuild,subGoal,Assembly.checked,seq,cons,memory,index,
    WidthScan.key,WidthScan.reserve,pair,TreeScan.Travel.plus,tree,appCode,Prefix.below,Prefix.holds,
    nonzeroTerm,Formula.neg,lower,size,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    Term.subst_zero]

def verify (ok : Respect f s) (w g₀ a b x m i : Term n) :
    Proof Δ (law f s w g₀ a b x m i) := by
  let A := law f s (rise w) (rise g₀) (rise a) (rise b) (rise x) (rise m) (.var 0)
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.conj (.eq _ _) (.eq _ _))
      (.conj (.imp (.eq _ _) .falsum) (.eq _ _))) (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero]
      exact initLaw _ _ _ _ _ _ _ _
    · simp only [A,atSuccessor,subLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (stepLaw ok (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i r

def final (ok : Respect f s) (h : Proof Δ (ready w g₀ a b x))
    (prior : Proof Δ (Prefix.below f (index w g₀ (tree a b x)) m)) :
    Proof Δ (Assembly.checked (build w g₀ a b x (memory s w g₀ a b x) (size x)) w g₀
      (equals (start w a b x) (tree a b x))) := by
  have v := (verify ok w g₀ a b x m (size x)).impElim (.conjIntro h (.conjIntro prior (withinSelf _)))
  have z := atEnd v.conjLeft
  have l := (imageMove w z).eqTrans ((imageNil _).eqTrans z.symmEq)
  have e := (mapTwo Lists.append (.refl _) l).eqTrans v.conjLeft.conjLeft
  exact v.conjRight.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (pairMove 1 (.refl _) (appMove a b e))))
end Cursor
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
