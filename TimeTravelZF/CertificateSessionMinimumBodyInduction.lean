import TimeTravelZF.CertificateSessionMinimumContextTableCertified
import TimeTravelZF.CertificateSessionMinimumBodyAtom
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

def formStep := ArithmeticTranslation.step valuePair
def forms (P : Program 2) : Spec := ⟨formulaArity,.proj 0,formStep,P⟩
def single (x : Term n) : Proof Δ (.eq (.unary (.proj 0) x) x) :=
  by
    let ρ : Fin 1 → Term n := Fin.cases x Fin.elim0
    exact .equation (.proj 0 ρ)
namespace Form
open Translation (split lhsLt rhsLt)
def build (m r x : Term n) (h : Proof Δ (holds P (fst m)
    (.app formStep (Read.args formStep x r (snd m))))) :
    Proof Δ ((forms P).result m r x) :=
  move (courseEquation formStep _ _) h

def atomic (C : Closed P) (m r x : Term n) : (forms P).Case m r (cons .zero x) := by
  intro Γ _ ok _
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  exact hit (Read.top formStep 0 x r (snd m))
    (move (unaryComp atomP _ _ (Read.payload formStep 0 x r (snd m)))
      (atom C _ (liveEq (Bounds.atomicArity x) ok)))

def negative (C : Closed P) (m r x : Term n) : (forms P).Case m r (cons .one x) := by
  intro Γ h ok fit
  have cap := replaceBound (.refl _) (single (cons .one x)) fit
  have lt := rightBound (Δ := Γ) .one x
  have key := sameLevel cap lt
  have ih := (forms P).usePrior h key (liveEq (Bounds.negativeArity x) ok)
    (replaceBound (.refl _) (single x).symmEq (withinPrev (extendBound cap lt)))
  have rd := Read.read (Read.payload formStep 1 x r (snd m))
    (Read.allowance formStep _ _ _) key
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  have e := Read.top (Δ := Γ) formStep 1 x r (snd m)
  exact skip 1 e rfl (hit e (move (appTag 2 _ _) (C.neg (move rd ih))))

def conjunction (C : Closed P) (m r x y : Term n) :
    (forms P).Case m r (split (.numeral 2) x y) := by
  intro Γ h ok fit
  let a := split (.numeral 2) x y
  have cap := replaceBound (.refl _) (single a) fit
  have live := bothLive (Bounds.andArity x y) ok
  have l := lhsLt (Δ := Γ) (.numeral 2) x y
  have u := rhsLt (Δ := Γ) (.numeral 2) x y
  have il := (forms P).usePrior h (sameLevel cap l) live.conjLeft
    (replaceBound (.refl _) (single x).symmEq (withinPrev (extendBound cap l)))
  have ir := (forms P).usePrior h (sameLevel cap u) live.conjRight
    (replaceBound (.refl _) (single y).symmEq (withinPrev (extendBound cap u)))
  have p := Read.payload (Δ := Γ) formStep 2 (Travel.pair x y) r (snd m)
  have t := Read.allowance (Δ := Γ) formStep a r (snd m)
  have el := Read.read ((unaryComp .leftCode _ _ p).eqTrans (pairFields.left x y)) t (sameLevel cap l)
  have er := Read.read ((unaryComp .rightCode _ _ p).eqTrans (pairFields.right x y)) t (sameLevel cap u)
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  have e := Read.top (Δ := Γ) formStep 2 (Travel.pair x y) r (snd m)
  exact skip 1 e rfl (skip 2 e rfl (hit e (combine C (move el il) (move er ir))))

def binder (C : Closed P) (m r x : Term n) : (forms P).Case m r (cons (.numeral 3) x) := by
  intro Γ h ok fit
  let a := cons (.numeral 3) x
  have cap := replaceBound (.refl _) (single a) fit
  have lt := rightBound (Δ := Γ) (.numeral 3) x
  have key := underBinder cap lt
  have ih := (forms P).usePrior h key (bodyLive (liveEq (Bounds.existentialArity x) ok))
    (replaceBound (.refl _) (single x).symmEq (prevAllowance (extendBound cap lt)))
  have rd := Read.read (Read.payload formStep 3 x r (snd m))
    (unaryComp .pred _ _ (Read.allowance formStep a r (snd m))) key
  refine build _ _ _ ?_
  unfold formStep ArithmeticTranslation.step
  have e := Read.top (Δ := Γ) formStep 3 x r (snd m)
  refine skip 1 e rfl (skip 2 e rfl (skip 3 e rfl (existsAt C (combine C ?_ (move rd ih)))))
  exact move (appPair 1 _ _ _) (C.mem _ _ _)

def nodes (C : Closed P) (m r tag x : Term n) : (forms P).Case m r (cons tag x) := by
  refine (forms P).dispatch 0 tag x (atomic C m r x) ?_
  refine (forms P).dispatch 1 _ x (negative C m r x) ?_
  refine (forms P).dispatch 2 _ x ((forms P).unpack 2 x (conjunction C m r)) ?_
  refine (forms P).dispatch 3 _ x (binder C m r x) ?_
  exact (forms P).impossible (Bounds.overflow Bounds.formRows _ x)

end Form

def bodyLiveAt (C : Closed P) (z m : Term n) (ok : Proof Δ (nonzeroTerm (.unary formulaArity x))) :
    Proof Δ (holds P z (.binary (ArithmeticTranslation.bodyAt valuePair) m x)) := by
  let ρ := slots m x
  have e : Proof Δ (.eq (.app (.proj 1) ρ) x) := .equation (.proj 1 ρ)
  have t : Proof Δ (.eq (.app (.proj 0) ρ) m) := .equation (.proj 0 ρ)
  have step : Prefix.Step (forms P).test :=
    (forms P).step (Bounds.nullEq Bounds.formRows) (Form.nodes C)
  exact move (binaryComp (paramCourse formStep) _ _ ρ
    (binaryComp .pairCode _ _ ρ e e) (binaryComp .add _ _ ρ e t))
    ((forms P).prove step z (.binary .add x m) ok
      (replaceBound (.refl _) (single x).symmEq (fitOfGap (addZero x))))

def body (C : Closed P) (z : Term n) (h : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (holds P z (.binary (ArithmeticTranslation.bodyAt valuePair) m x)) :=
  bodyLiveAt C z m (needLive (Bounds.initial h))

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
