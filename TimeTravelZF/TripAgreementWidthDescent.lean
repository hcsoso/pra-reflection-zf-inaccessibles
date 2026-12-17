import TimeTravelZF.TripAgreementWidthFall

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}

def moveFall (eq : Proof Δ (.eq a b))
    (h : Proof Δ ((descent s t).Falls b)) : Proof Δ ((descent s t).Falls a) := by
  have e := mapOne (next s t) eq
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft h)) ?_)) ?_
  · exact (mapOne (test s t) (PRA.under _ e.symmEq)).eqTrans assumeEq
  · exact replaceBound (mapOne .leftCode eq.symmEq) (mapOne .succ (mapOne .leftCode e.symmEq))
      (.conjRight h)

def moveBad (eq : Proof Δ (.eq a b))
    (h : Proof Δ ((descent s t).good a).neg) : Proof Δ ((descent s t).good b).neg :=
  .impIntro (.impElim (PRA.under _ h) ((mapOne (test s t) (PRA.under _ eq)).eqTrans assumeEq))

def movePack (z : Params (Term n)) (eq : Proof Δ (.eq a b)) :
    Proof Δ (.eq (pack a z) (pack b z)) := mapTwo .pairCode eq (.refl _)

def impossible (paths : Rules s t) (rel : Source.Clause.Rel)
    (h : Failure Δ s t z (joinCode (Orient.tag rel) a b)) : Proof Δ .falsum :=
  .impElim h.lost (paths.atom rel h.info)

def stepAt (paths : Rules s t) (a : Term n) (z : Params (Term n))
    (h : Proof Δ ((descent s t).good (pack a z)).neg) :
    Proof Δ ((descent s t).Falls (pack a z)) := by
  refine byFormula (failure h).info.src ?_
  intro j lt
  refine .impIntro ?_
  have e : Proof (Formula.eq a (tagTerm j (tl a)) :: Δ) (.eq a (tagTerm j (tl a))) := assumeEq
  have eq := movePack z e
  have bad := moveBad eq (PRA.under _ h)
  refine moveFall eq ?_
  match j with
  | 0 =>
    have p := movePack z (syntaxPair (Δ := Formula.eq a (tagTerm 0 (tl a)) :: Δ) 0 (tl a))
    exact .absurd (impossible paths .eq (failure (moveBad p bad)))
  | 1 =>
    have p := movePack z (syntaxPair (Δ := Formula.eq a (tagTerm 1 (tl a)) :: Δ) 1 (tl a))
    exact .absurd (impossible paths .mem (failure (moveBad p bad)))
  | 2 => exact negFall paths (failure bad)
  | 3 =>
    have p := movePack z (syntaxPair (Δ := Formula.eq a (tagTerm 3 (tl a)) :: Δ) 3 (tl a))
    exact moveFall p (joinFall paths (failure (moveBad p bad)))
  | 4 => exact bindFall paths (failure bad)
  | j+5 => exact False.elim (by omega)

def step (paths : Rules s t) : (descent s t).Step := by
  intro m Γ w h
  have e := rebuild (Δ := Γ) w
  exact moveFall e.symmEq (stepAt paths _ _ (moveBad e.symmEq h))

def uniform (paths : Rules s t) (h : Data Δ s t z a) : Proof Δ (goal s t z a) :=
  success h ((descent s t).certify (step paths) (pack a z))

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
