import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScopeAtoms
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BodyInduction
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b i r m : Term n}
set_option maxHeartbeats 260000
set_option maxRecDepth 6000

variable {P : Program 2}

open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Script.Scan (needLive)

namespace Scope
open Bounds (valid)

variable {d w u v : Term n}
open ValueProgram (graphs)
namespace Form
open Translation (split lhsLt rhsLt)
def build (m r x : Term n) (h : Proof Δ (holds predicate (forms.width m r)
    (.app formStep (Read.args formStep x r (snd m))))) :
    Proof Δ (forms.result m r x) :=
  move (courseEquation formStep _ _) h

def atomic (m r x : Term n) : forms.Case m r (cons .zero x) := by
  intro Γ _ ok _ _
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  exact hit (Read.top formStep 0 x r (snd m))
    (move (unaryComp atomP _ _ (Read.payload formStep 0 x r (snd m)))
      (atom _ (Bounds.transport (Bounds.atomicArity x) ok)))

def negative (m r x : Term n) : forms.Case m r (cons .one x) := by
  intro Γ h ok fit tall
  have cap := replaceBound (.refl _) (single (cons .one x)) fit
  have lt := rightBound (Δ := Γ) .one x
  have key := sameLevel cap lt
  have ih := forms.usePrior h key (Bounds.transport (Bounds.negativeArity x) ok)
    (replaceBound (.refl _) (single x).symmEq (withinPrev (extendBound cap lt))) tall
  have rd := Read.read (Read.payload formStep 1 x r (snd m))
    (Read.allowance formStep _ _ _) key
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  have e := Read.top (Δ := Γ) formStep 1 x r (snd m)
  exact skip 1 e rfl (hit e (move (appTag 2 _ _) (give (liveEq (Script.Scan.negScope _ _).symmEq (take (move rd ih))))))

def conjunction (m r x y : Term n) :
    forms.Case m r (split (.numeral 2) x y) := by
  intro Γ h ok fit tall
  let a := split (.numeral 2) x y
  have cap := replaceBound (.refl _) (single a) fit
  have live := Bounds.splitAt (Bounds.andArity x y) ok
  have l := lhsLt (Δ := Γ) (.numeral 2) x y
  have u := rhsLt (Δ := Γ) (.numeral 2) x y
  have il := forms.usePrior h (sameLevel cap l) live.conjLeft
    (replaceBound (.refl _) (single x).symmEq (withinPrev (extendBound cap l))) tall
  have ir := forms.usePrior h (sameLevel cap u) live.conjRight
    (replaceBound (.refl _) (single y).symmEq (withinPrev (extendBound cap u))) tall
  have p := Read.payload (Δ := Γ) formStep 2 (Travel.pair x y) r (snd m)
  have t := Read.allowance (Δ := Γ) formStep a r (snd m)
  have el := Read.read ((unaryComp .leftCode _ _ p).eqTrans (pairFields.left x y)) t (sameLevel cap l)
  have er := Read.read ((unaryComp .rightCode _ _ p).eqTrans (pairFields.right x y)) t (sameLevel cap u)
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  have e := Read.top (Δ := Γ) formStep 2 (Travel.pair x y) r (snd m)
  exact skip 1 e rfl (skip 2 e rfl (hit e (combine (move el il) (move er ir))))

def binder (m r x : Term n) : forms.Case m r (cons (.numeral 3) x) := by
  intro Γ h ok fit tall
  let a := cons (.numeral 3) x
  have cap := replaceBound (.refl _) (single a) fit
  have lt := rightBound (Δ := Γ) (.numeral 3) x
  have key := underBinder cap lt
  have live := positive (extendBound cap lt)
  have dep := Rename.descendDepth tall live
  have ih := forms.usePrior h key (alter dep.symmEq (.refl _) (Bounds.childBound ok))
    (replaceBound (.refl _) (single x).symmEq (prevAllowance (extendBound cap lt))) (down tall live)
  have rd := Read.read (Read.payload formStep 3 x r (snd m))
    (unaryComp .pred _ _ (Read.allowance formStep a r (snd m))) key
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  have e := Read.top (Δ := Γ) formStep 3 x r (snd m)
  refine skip 1 e rfl (skip 2 e rfl (skip 3 e rfl (existsAt (combine ?_ (move rd (shift (mapOne .succ dep) ih))))))
  let v := Read.args formStep a r (snd m)
  have p : Proof Γ (.eq (.app (.proj 2) v) (snd m)) := .equation (.proj 2 v)
  let j := distance m r
  have f := (binaryComp .add _ _ v (binaryComp .sub _ _ v p (Read.allowance _ _ _ _))
    (constantAt 1 _)).eqTrans ((addSucc j .zero).eqTrans (mapOne .succ (addZero j)))
  exact move (binaryComp .nodeCode _ _ v (constantAt 1 _) (binaryComp .pairCode _ _ v (constantAt 0 _) f))
    (give (Clauses.atomScope 1 (by decide) (cover 2 j 0 (by decide)) (withinSelf _)))

def nodes (m r tag x : Term n) : forms.Case m r (cons tag x) := by
  refine forms.dispatch 0 tag x (atomic m r x) ?_
  refine forms.dispatch 1 _ x (negative m r x) ?_
  refine forms.dispatch 2 _ x (forms.unpack 2 x (conjunction m r)) ?_
  refine forms.dispatch 3 _ x (binder m r x) ?_
  exact forms.impossible (Bounds.overflow Bounds.formRows _ x)


end Form

def body (adm : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (fitsAt (.unary .succ m) (.binary (ArithmeticTranslation.bodyAt valuePair) m x)) := by
  let ρ := slots m x
  have e : Proof Δ (.eq (.app (.proj 1) ρ) x) := .equation (.proj 1 ρ)
  have t : Proof Δ (.eq (.app (.proj 0) ρ) m) := .equation (.proj 0 ρ)
  have step : Prefix.Step forms.test :=
    forms.step (Bounds.nullEq Bounds.formRows) Form.nodes
  let b := Term.binary .add x m
  let z := Travel.pair .zero b
  have q := pairFields.right (Γ := Δ) .zero b
  have cap := replaceBound q.symmEq (.refl _) (fitOfGap (Δ := Δ) (Proof.refl b))
  have f := (mapTwo .sub q (.refl x)).eqTrans (cancelFirst _ _)
  let p := forms.extract (Prefix.run forms.test step (Travel.pair x x) z)
    (alter f.symmEq (.refl _) (Bounds.initial adm))
    (replaceBound (.refl _) (single x).symmEq (fitOfGap (addZero x))) cap
  exact take (move ((binaryComp (paramCourse formStep) _ _ ρ
    (binaryComp .pairCode _ _ ρ e e) (binaryComp .add _ _ ρ e t)).eqTrans
      (mapTwo (paramCourse formStep) (.refl _) q.symmEq)) (shift (mapOne .succ f) p))

end Scope
end TimeTravelZF.Arithmetic.Certificate.BodyInduction
