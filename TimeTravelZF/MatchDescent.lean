import TimeTravelZF.MatchFall

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

structure Rules (q : Program 3) (s t : Program 2) where
  paths : Compare.BinderPaths q
  atoms : Orient.Rules q
  tail : Align.Tail s t

def rules (extra : Program 3) (tail : Align.Tail s t) : Rules (Clauses.checker extra) s t :=
  ⟨Compare.binderPaths (Clauses.books extra),Clauses.rules extra,tail⟩

def moveFall (eq : Proof Δ (.eq a b))
    (h : Proof Δ ((descent q s t).Falls b)) : Proof Δ ((descent q s t).Falls a) := by
  have e := mapOne (next q s t) eq
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft h)) ?_)) ?_
  · exact (mapOne (test q s t) (PRA.under _ e.symmEq)).eqTrans assumeEq
  · exact replaceBound (mapOne .leftCode eq.symmEq) (mapOne .succ (mapOne .leftCode e.symmEq))
      (.conjRight h)

def moveBad (eq : Proof Δ (.eq a b))
    (h : Proof Δ ((descent q s t).good a).neg) : Proof Δ ((descent q s t).good b).neg :=
  .impIntro (.impElim (PRA.under _ h) ((mapOne (test q s t) (PRA.under _ eq)).eqTrans assumeEq))

def movePack (z : Params (Term n)) (eq : Proof Δ (.eq a b)) :
    Proof Δ (.eq (pack a z) (pack b z)) := mapTwo .pairCode eq (.refl _)

def impossible (paths : Rules q s t) (rel : Source.Clause.Rel)
    (h : Failure Δ q s t z (joinCode (Orient.tag rel) a b)) : Proof Δ .falsum :=
  .impElim h.lost (atom paths.atoms paths.tail rel h.info)

def stepAt (paths : Rules q s t) (a : Term n) (z : Params (Term n))
    (h : Proof Δ ((descent q s t).good (pack a z)).neg) :
    Proof Δ ((descent q s t).Falls (pack a z)) := by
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
  | 2 => exact negFall paths.paths.toPaths (failure bad)
  | 3 =>
    have p := movePack z (syntaxPair (Δ := Formula.eq a (tagTerm 3 (tl a)) :: Δ) 3 (tl a))
    exact moveFall p (joinFall paths.paths.toPaths (failure (moveBad p bad)))
  | 4 => exact bindFall paths.paths (failure bad)
  | j+5 => exact False.elim (by omega)

def step (paths : Rules q s t) : (descent q s t).Step := by
  intro m Γ w h
  have e := rebuild (Δ := Γ) w
  exact moveFall e.symmEq (stepAt paths _ _ (moveBad e.symmEq h))

def uniform (paths : Rules q s t) (h : Info Δ s t z a) : Proof Δ (goal q s t z a) :=
  success h ((descent q s t).certify (step paths) (pack a z))

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
