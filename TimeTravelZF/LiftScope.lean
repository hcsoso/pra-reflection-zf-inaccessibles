import TimeTravelZF.LiftChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Lift
open Script.Scan

variable {s : Shift}

def moveFall {q t : Term n} (eq : Proof Δ (.eq q t))
    (h : Proof Δ ((descent s).Falls t)) : Proof Δ ((descent s).Falls q) := by
  have e := mapOne (next s) eq
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft h)) ?_)) ?_
  · exact (mapOne (test s) (PRA.under _ e.symmEq)).eqTrans assumeEq
  · exact replaceBound (mapOne .leftCode eq.symmEq) (mapOne .succ (mapOne .leftCode e.symmEq))
      (.conjRight h)

def moveRequest {a b : Term n} (r k d : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (request a r k d) (request b r k d)) :=
  mapTwo .pairCode e (.refl _)

def atomicImpossible (j : Nat) (lt : j < 2) {x y r k d : Term n}
    (h : Failure s Δ (joinCode j x y) r k d) : Proof Δ .falsum :=
  .impElim (s.atom j lt x y r k d h.valid) h.lost

def stepAt (a r k d : Term n) (h : Failure s Δ a r k d) :
    Proof Δ ((descent s).Falls (request a r k d)) := by
  refine byFormula h.valid ?_
  intro j lt
  refine .impIntro ?_
  have e : Proof (Formula.eq a (tagTerm j (tl a)) :: Δ) (.eq a (tagTerm j (tl a))) := assumeEq
  have bad := (h.weaken _).move e
  refine moveFall (moveRequest r k d e) ?_
  match j with
  | 0 => exact .absurd (atomicImpossible 0 (by decide) (bad.move (syntaxPair 0 _)))
  | 1 => exact .absurd (atomicImpossible 1 (by decide) (bad.move (syntaxPair 1 _)))
  | 2 => exact negFall bad
  | 3 =>
    have p := syntaxPair (Δ := (Formula.eq a (tagTerm 3 (tl a))) :: Δ) 3 (tl a)
    exact moveFall (moveRequest r k d p) (joinFall (bad.move p))
  | 4 => exact existsFall bad
  | j+5 => exact False.elim (by omega)

def step (s : Shift) : (descent s).Step := by
  intro m Γ q h
  let a := Term.unary .leftCode q
  let u := Term.unary .rightCode q
  let r := Term.unary .leftCode u
  let v := Term.unary .rightCode u
  let k := Term.unary .leftCode v
  let d := Term.unary .rightCode v
  have e : Proof Γ (.eq (request a r k d) q) :=
    (mapTwo .pairCode (.refl a) ((mapTwo .pairCode (.refl r) (PairRange.allPairs v)).eqTrans
      (PairRange.allPairs u))).eqTrans (PairRange.allPairs q)
  refine moveFall e.symmEq (stepAt a r k d (failure ?_))
  exact .impIntro (.impElim (PRA.under _ h) ((mapOne (test s) (PRA.under _ e.symmEq)).eqTrans assumeEq))

def preserve (s : Shift) {a d r : Term n} (k : Term n) (fit : Proof Δ (Internal.lower r a))
    (ok : Proof Δ (fitsAt d a)) :
    Proof Δ (fitsAt (.unary s.width d) (Rename.entry s.indexMap a r k)) :=
  success fit ok ((descent s).certify (step s) (request a r k d))

def formulaScope {a d : Term n} (ok : Proof Δ (fitsAt d a)) :
    Proof Δ (fitsAt (.unary .succ d) (.unary formulaLift a)) :=
  liveEq (mapTwo scopedZF (.refl _) (Rename.liftLaunch a).symmEq)
    (preserve ordinary (Rename.key a .zero) (withinSelf a) ok)

end TreeScan.Lift
end TimeTravelZF.Aux.Replay.Numeric.Internal
