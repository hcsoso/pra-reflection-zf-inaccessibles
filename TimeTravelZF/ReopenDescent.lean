import TimeTravelZF.ReopenChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Reopen
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq
  addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n}

def moveFall {q v : Term n} (eq : Proof Δ (.eq q v))
    (h : Proof Δ (descent.Falls v)) : Proof Δ (descent.Falls q) := by
  have e := mapOne next eq
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft h)) ?_)) ?_
  · exact (mapOne test (PRA.under _ e.symmEq)).eqTrans assumeEq
  · exact replaceBound (mapOne .leftCode eq.symmEq) (mapOne .succ (mapOne .leftCode e.symmEq))
      (.conjRight h)

def moveBad {q v : Term n} (eq : Proof Δ (.eq q v))
    (h : Proof Δ (descent.good q).neg) : Proof Δ (descent.good v).neg :=
  .impIntro (.impElim (PRA.under _ h) ((mapOne test (PRA.under _ eq)).eqTrans assumeEq))

def atomicImpossible (j : Nat) (lt : j < 2)
    (h : Failure Δ (joinCode j x y) r k t w d) : Proof Δ .falsum :=
  .impElim h.lost (Offset.atom j lt h.sync)

def stepAt (a r k t w d : Term n)
    (h : Proof Δ (descent.good (Commute.request a r k t w d)).neg) :
    Proof Δ (descent.Falls (Commute.request a r k t w d)) := by
  refine byFormula (failure h).valid ?_
  intro j lt
  refine .impIntro ?_
  have e : Proof (Formula.eq a (tagTerm j (tl a)) :: Δ) (.eq a (tagTerm j (tl a))) := assumeEq
  have eq := Lift.moveRequest (Rename.key r t) (Rename.key k w) d e
  have bad := moveBad eq (PRA.under _ h)
  refine moveFall eq ?_
  match j with
  | 0 =>
    have p := Lift.moveRequest (Rename.key r t) (Rename.key k w) d (syntaxPair (Δ := Formula.eq a (tagTerm 0 (tl a)) :: Δ) 0 (tl a))
    exact .absurd (atomicImpossible 0 (by decide) (failure (moveBad p bad)))
  | 1 =>
    have p := Lift.moveRequest (Rename.key r t) (Rename.key k w) d (syntaxPair (Δ := Formula.eq a (tagTerm 1 (tl a)) :: Δ) 1 (tl a))
    exact .absurd (atomicImpossible 1 (by decide) (failure (moveBad p bad)))
  | 2 => exact negFall (failure bad)
  | 3 =>
    have p := Lift.moveRequest (Rename.key r t) (Rename.key k w) d (syntaxPair (Δ := Formula.eq a (tagTerm 3 (tl a)) :: Δ) 3 (tl a))
    exact moveFall p (joinFall (failure (moveBad p bad)))
  | 4 => exact existsFall (failure bad)
  | j+5 => exact False.elim (by omega)

def step : descent.Step := by
  intro m Γ q h
  let a := Term.unary .leftCode q
  let u := Term.unary .rightCode q
  let b := Term.unary .leftCode u
  let v := Term.unary .rightCode u
  let c := Term.unary .leftCode v
  let d := Term.unary .rightCode v
  have e : Proof Γ (.eq (Commute.request a (.unary .leftCode b) (.unary .leftCode c)
      (.unary .rightCode b) (.unary .rightCode c) d) q) :=
    (mapTwo .pairCode (.refl a) ((mapTwo .pairCode (PairRange.allPairs b)
      ((mapTwo .pairCode (PairRange.allPairs c) (.refl d)).eqTrans (PairRange.allPairs v))).eqTrans
      (PairRange.allPairs u))).eqTrans (PairRange.allPairs q)
  exact moveFall e.symmEq (stepAt _ _ _ _ _ _ (moveBad e.symmEq h))

def uniform (u : Offset Δ a r k t w) (valid : Proof Δ (fitsAt d a)) :
    Proof Δ (restores a r k t w) :=
  success u valid (descent.certify step (Commute.request a r k t w d))

end TreeScan.Reopen
end TimeTravelZF.Aux.Replay.Numeric.Internal
