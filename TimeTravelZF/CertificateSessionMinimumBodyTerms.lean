import TimeTravelZF.CertificateSessionMinimumBodyValue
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

namespace Value
open Translation
variable (C : Closed P)
include C
def variableRule (m r x : Term n) : (terms P).Case m r (cons .zero x) := by
  intro Γ _ _ _
  refine build _ _ _ (fun j => ?_)
  unfold branch
  refine hit (Read.top termStep 0 x r (snd m)) ?_
  exact move (appPair 0 _ _ _) (C.eq _ _ _)

def zeroRule (m r x : Term n) : (terms P).Case m r (cons .one x) := by
  intro Γ _ _ _
  refine build _ _ _ (fun j => ?_)
  unfold branch
  have e := Read.top (Δ := Γ) termStep 1 x r (snd m)
  exact skip 1 e rfl (hit e (fixedApp C _ _ _))

def successorRule (m r x : Term n) : (terms P).Case m r (cons (.numeral 2) x) := by
  intro Γ h ok fit
  let a := cons (.numeral 2) x
  have cap := replaceBound (.refl _) (doubleEq a) fit
  have lt := rightBound (Δ := Γ) (.numeral 2) x
  have key := underBinder (extendBound cap (baseFit a)) lt
  have ih := unpack ((terms P).usePrior h key (liveEq (Bounds.nextEq x) ok)
    (replaceBound (.refl _) (doubleEq x).symmEq (backOne cap lt)))
  have rd := Read.read (Read.payload termStep 2 x r (snd m))
    (unaryComp .pred _ _ (Read.allowance termStep a r (snd m))) key
  have u := move (unaryComp .leftCode _ _ rd) ih.conjLeft
  refine build _ _ _ (fun j => ?_)
  unfold branch
  have e := Read.top (Δ := Γ) termStep 2 x r (snd m)
  exact skip 1 e rfl (skip 2 e rfl (hit e (existsAt C (combine C u (fixedApp C _ _ _)))))

def binaryRule (j : Nat) (m r x y : Term n) (tag : PSum (j = 3) (j = 4)) (ar : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary termArity
      (Translation.split (.numeral j) x y)) (joinValue (.unary termArity x) (.unary termArity y)))) :
    (terms P).Case m r (Translation.split (.numeral j) x y) := by
  intro Γ h ok fit
  let a := Translation.split (.numeral j) x y
  have cap := replaceBound (.refl _) (doubleEq a) fit
  have live := bothLive ar ok
  have l := lhsLt (Δ := Γ) (.numeral j) x y
  have u := rhsLt (Δ := Γ) (.numeral j) x y
  have il := unpack ((terms P).usePrior h (binaryKey cap l) live.conjLeft
    (replaceBound (.refl _) (doubleEq x).symmEq (backTwo cap l)))
  have ir := unpack ((terms P).usePrior h (binaryKey cap u) live.conjRight
    (replaceBound (.refl _) (doubleEq y).symmEq (backTwo cap u)))
  have p := Read.payload (Δ := Γ) termStep j (Travel.pair x y) r (snd m)
  have t := binaryComp .sub _ _ _ (Read.allowance (Δ := Γ) termStep a r (snd m)) (constantAt 2 _)
  have el := Read.read ((unaryComp .leftCode _ _ p).eqTrans (pairFields.left x y)) t (binaryKey cap l)
  have er := Read.read ((unaryComp .rightCode _ _ p).eqTrans (pairFields.right x y)) t (binaryKey cap u)
  have L := move (unaryComp .rightCode _ _ el) il.conjRight
  have R := move (unaryComp .leftCode _ _ er) ir.conjLeft
  refine build _ _ _ (fun i => ?_)
  unfold branch
  have e := Read.top (Δ := Γ) termStep j (Travel.pair x y) r (snd m)
  rcases tag with rfl | rfl
  · exact skip 1 e rfl (skip 2 e rfl (skip 3 e rfl (hit e (joined C _ L R))))
  · exact skip 1 e rfl (skip 2 e rfl (skip 3 e rfl (skip 4 e rfl (joined C _ L R))))

def nodes (C : Closed P) (m r tag x : Term n) : (terms P).Case m r (cons tag x) := by
  refine (terms P).dispatch 0 tag x (variableRule C m r x) ?_
  refine (terms P).dispatch 1 _ x (zeroRule C m r x) ?_
  refine (terms P).dispatch 2 _ x (successorRule C m r x) ?_
  refine (terms P).dispatch 3 _ x ((terms P).unpack 3 x (fun a b =>
    binaryRule C 3 m r a b (.inl rfl) (Bounds.plusEq a b))) ?_
  refine (terms P).dispatch 4 _ x ((terms P).unpack 4 x (fun a b =>
    binaryRule C 4 m r a b (.inr rfl) (Bounds.timesEq a b))) ?_
  exact (terms P).impossible (Bounds.overflow Bounds.termRows _ x)

def valid (z : Term n) (ok : Proof Δ (nonzeroTerm (.unary termArity x))) :
    Proof Δ (both P z (.unary valuePair x)) := by
  let ρ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) ρ) x) := .equation (.proj 0 ρ)
  have t := (binaryComp .mul _ _ ρ (constantAt 2 _) e).eqTrans (twiceEq x)
  have step : Prefix.Step (terms P).test := (terms P).step (Bounds.nullEq Bounds.termRows) (nodes C)
  exact unpack (move (binaryComp (paramCourse termStep) _ _ ρ
    (binaryComp .pairCode _ _ ρ e t) t)
    ((terms P).prove step z (twice x) ok (replaceBound (.refl _) (doubleEq x).symmEq
      (fitOfGap (addZero (twice x))))))

end Value

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
