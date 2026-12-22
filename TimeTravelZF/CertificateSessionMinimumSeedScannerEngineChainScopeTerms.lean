import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScopeValues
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

namespace Values
open Translation
def successorRule (m r x : Term n) : terms.Case m r (cons (.numeral 2) x) := by
  intro Γ h ok fit tall
  let a := cons (.numeral 2) x
  have cap := replaceBound (.refl _) (doubleEq a) fit
  have lt := rightBound (Δ := Γ) (.numeral 2) x
  have key := underBinder (extendBound cap (baseFit a)) lt
  have hi := positive (extendBound (extendBound cap (baseFit a)) lt)
  have ih := unpack (terms.usePrior h key (Bounds.transport (Bounds.nextEq x) ok)
    (replaceBound (.refl _) (doubleEq x).symmEq (backOne cap lt)) (down tall hi))
  have rd := Read.read (Read.payload termStep 2 x r (snd m))
    (unaryComp .pred _ _ (Read.allowance termStep a r (snd m))) key
  have u := move (unaryComp .leftCode _ _ rd) (shift (oneEq tall hi) ih.conjLeft)
  refine build _ _ _ (fun j hj => ?_)
  unfold Value.branch
  have e := Read.top (Δ := Γ) termStep 2 x r (snd m)
  exact skip 1 e rfl (skip 2 e rfl (hit e (existsAt (combine u (fixed _ (graphs.succ j)
    (ZF.Omega.scoped_successor (by decide : 0 < 4) (by omega)) (cover 4 (.binary .add (fst m) (distance m r))))))))

def binaryRule (j : Nat) (m r x y : Term n) (tag : PSum (j = 3) (j = 4)) (ar : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary termArity
      (Translation.split (.numeral j) x y)) (joinValue (.unary termArity x) (.unary termArity y)))) :
    terms.Case m r (Translation.split (.numeral j) x y) := by
  intro Γ h ok fit tall
  let a := Translation.split (.numeral j) x y
  have cap := replaceBound (.refl _) (doubleEq a) fit
  have live := Bounds.splitAt ar ok
  have l := lhsLt (Δ := Γ) (.numeral j) x y
  have u := rhsLt (Δ := Γ) (.numeral j) x y
  have dec := twoEq tall (doubleStep cap l)
  have il := unpack (terms.usePrior h (binaryKey cap l) live.conjLeft
    (replaceBound (.refl _) (doubleEq x).symmEq (backTwo cap l)) dec.conjLeft)
  have ir := unpack (terms.usePrior h (binaryKey cap u) live.conjRight
    (replaceBound (.refl _) (doubleEq y).symmEq (backTwo cap u)) dec.conjLeft)
  have p := Read.payload (Δ := Γ) termStep j (Travel.pair x y) r (snd m)
  have t := binaryComp .sub _ _ _ (Read.allowance (Δ := Γ) termStep a r (snd m)) (constantAt 2 _)
  have el := Read.read ((unaryComp .leftCode _ _ p).eqTrans (pairFields.left x y)) t (binaryKey cap l)
  have er := Read.read ((unaryComp .rightCode _ _ p).eqTrans (pairFields.right x y)) t (binaryKey cap u)
  have L := move (unaryComp .rightCode _ _ el) (shift dec.conjRight il.conjRight)
  have R := move (unaryComp .leftCode _ _ er) (shift dec.conjRight ir.conjLeft)
  refine build _ _ _ (fun i hi => ?_)
  unfold Value.branch
  have e := Read.top (Δ := Γ) termStep j (Travel.pair x y) r (snd m)
  rcases tag with rfl | rfl
  · exact skip 1 e rfl (skip 2 e rfl (skip 3 e rfl (hit e (joined (graphs.add i) (ZF.Omega.scoped_add (by decide : 1 < 5) (by decide) (by omega)) L R))))
  · exact skip 1 e rfl (skip 2 e rfl (skip 3 e rfl (skip 4 e rfl (joined (graphs.mul i) (ZF.Omega.scoped_mul (by decide : 1 < 5) (by decide) (by omega)) L R))))

def nodes (m r tag x : Term n) : terms.Case m r (cons tag x) := by
  refine terms.dispatch 0 tag x (variableRule m r x) ?_
  refine terms.dispatch 1 _ x (zeroRule m r x) ?_
  refine terms.dispatch 2 _ x (successorRule m r x) ?_
  refine terms.dispatch 3 _ x (terms.unpack 3 x (fun a b =>
    binaryRule 3 m r a b (.inl rfl) (Bounds.plusEq a b))) ?_
  refine terms.dispatch 4 _ x (terms.unpack 4 x (fun a b =>
    binaryRule 4 m r a b (.inr rfl) (Bounds.timesEq a b))) ?_
  exact terms.impossible (Bounds.overflow Bounds.termRows _ x)


def valid (ok : Proof Δ (Bounds.inTerm w x)) :
    Proof Δ (both predicate (next3 w) (.unary valuePair x)) := by
  let ρ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) ρ) x) := .equation (.proj 0 ρ)
  have t := (binaryComp .mul _ _ ρ (constantAt 2 _) e).eqTrans (twiceEq x)
  have step : Prefix.Step terms.test := terms.step (Bounds.nullEq Bounds.termRows) nodes
  let m := Travel.pair w (twice x)
  let l := pairFields.left (Γ := Δ) w (twice x)
  let q := pairFields.right (Γ := Δ) w (twice x)
  have cap := replaceBound q.symmEq (.refl _) (withinSelf (Δ := Δ) (twice x))
  have h := terms.extract (Prefix.run terms.test step (Travel.pair x (twice x)) m)
    (alter l.symmEq (.refl _) ok) (replaceBound (.refl _) (doubleEq x).symmEq
      (fitOfGap (addZero (twice x)))) cap
  have f := (mapTwo .sub q (.refl (twice x))).eqTrans (diffSelf _)
  have z : Proof Δ (.eq (terms.width m (twice x)) (next3 w)) :=
    mapOne .succ (mapOne .succ (mapOne .succ ((mapTwo .add l f).eqTrans (addZero _))))
  exact unpack ((mapTwo (pairTest predicate) z.symmEq
    ((binaryComp (paramCourse termStep) _ _ ρ (binaryComp .pairCode _ _ ρ e t) t).eqTrans
      (mapTwo (paramCourse termStep) (.refl _) q.symmEq))).eqTrans h)

end Values

end Scope
end TimeTravelZF.Arithmetic.Certificate.BodyInduction
