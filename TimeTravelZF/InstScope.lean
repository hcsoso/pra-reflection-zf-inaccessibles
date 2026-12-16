import TimeTravelZF.InstChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan Rename

variable {a b x y h i d k r : Term n}
def moveFall {q t : Term n} (eq : Proof Δ (.eq q t))
    (h : Proof Δ (descent.Falls t)) : Proof Δ (descent.Falls q) := by
  have e := mapOne next eq
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft h)) ?_)) ?_
  · exact (mapOne test (PRA.under _ e.symmEq)).eqTrans assumeEq
  · exact replaceBound (mapOne .leftCode eq.symmEq) (mapOne .succ (mapOne .leftCode e.symmEq))
      (.conjRight h)

def atomicImpossible (j : Nat) (lt : j < 2) {x y r k d : Term n}
    (h : Failure Δ (joinCode j x y) r k d) : Proof Δ .falsum :=
  .impElim (atomScope j lt x y r k d h.slot h.valid) h.lost

def stepAt (a r k d : Term n) (h : Failure Δ a r k d) :
    Proof Δ (descent.Falls (Lift.request a r k d)) := by
  refine byFormula h.valid ?_
  intro j lt
  refine .impIntro ?_
  have e : Proof (Formula.eq a (tagTerm j (tl a)) :: Δ) (.eq a (tagTerm j (tl a))) := assumeEq
  have bad := (h.weaken _).move e
  refine moveFall (Lift.moveRequest r k d e) ?_
  match j with
  | 0 => exact .absurd (atomicImpossible 0 (by decide) (bad.move (syntaxPair 0 _)))
  | 1 => exact .absurd (atomicImpossible 1 (by decide) (bad.move (syntaxPair 1 _)))
  | 2 => exact negFall bad
  | 3 =>
    have p := syntaxPair (Δ := (Formula.eq a (tagTerm 3 (tl a))) :: Δ) 3 (tl a)
    exact moveFall (Lift.moveRequest r k d p) (joinFall (bad.move p))
  | 4 => exact existsFall bad
  | j+5 => exact False.elim (by omega)

def step : descent.Step := by
  intro m Γ q h
  let a := Term.unary .leftCode q
  let u := Term.unary .rightCode q
  let r := Term.unary .leftCode u
  let v := Term.unary .rightCode u
  let k := Term.unary .leftCode v
  let d := Term.unary .rightCode v
  have e : Proof Γ (.eq (Lift.request a r k d) q) :=
    (mapTwo .pairCode (.refl a) ((mapTwo .pairCode (.refl r) (PairRange.allPairs v)).eqTrans
      (PairRange.allPairs u))).eqTrans (PairRange.allPairs q)
  refine moveFall e.symmEq (stepAt a r k d (failure ?_))
  exact .impIntro (.impElim (PRA.under _ h) ((mapOne test (PRA.under _ e.symmEq)).eqTrans assumeEq))


def scope (valid : Proof Δ (fitsAt (.unary .succ d) a))
    (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (fitsAt d (.binary formulaInstantiate a i)) := by
  have e := (mapTwo (Δ := Δ) .sub (pairFields.left a i) (.refl a)).eqTrans (diffSelf _)
  have v := (mapTwo .add e (pairFields.right a i)).eqTrans (zeroAdd _)
  have slot := replaceBound (.refl _) (mapOne .succ v.symmEq) lt
  have ok := success (Rename.initial a i) slot valid
    (descent.certify step (Lift.request a a (Rename.key a i) d))
  exact liveEq (mapTwo scopedZF (.refl d) (Rename.launch instantiateIndex a i).symmEq) ok

end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
