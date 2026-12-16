import TimeTravelZF.OrientSearch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Orient
open Script.Scan Lowering Single ZF.Bisimulation

variable {m : Nat} {xs : Fin m → Term n} {u v p f : Program m}
variable {q : Program 3} {x y a b g d l r : Term n}

def move {t : Term n} (bad : Proof Δ (agrees g a).neg) (e : Proof Δ (.eq g t)) :
    Proof Δ (agrees t a).neg := by
  have l := mapTwo Source.Clause.search e (.refl a)
  have u := mapTwo .contextMember e.symmEq (.refl a)
  exact .impIntro (.impElim (PRA.under _ bad)
    ((PRA.under _ l).eqTrans (assumeEq.eqTrans (PRA.under _ u))))

def nonempty (bad : Proof Δ (agrees g a).neg) : Proof Δ (nonzeroTerm g) :=
  .impIntro (.impElim (move (PRA.under _ bad) assumeEq) (empty a))

def drop {t : Term n} (bad : Proof Δ (agrees g a).neg) (e : Proof Δ (.eq t (tl g))) :
    Proof Δ (agrees t a).neg := by
  have cell := (mapTwo .nodeCode (.refl (hd g)) e).eqTrans (PairRange.nonempty (nonempty bad))
  exact .impIntro (.impElim (PRA.under _ (move bad cell.symmEq))
    (cons (hd g) (g := t) (a := a) assumeEq))

def claim (a g i : Term n) :=
  Formula.conj (agrees (after g i) a).neg (Internal.lower (.binary .sub g i) (after g i))

def advance (a g i : Term n) (h : Proof Δ (claim a g i)) :
    Proof Δ (claim a g (.unary .succ i)) := by
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases (after g i) Fin.elim0) (.refl _))
  have bad := Proof.conjLeft h
  exact .conjIntro (drop bad step) (nextFit g i (nonempty bad) (.conjRight h))

def last (a g : Term n) (bad : Proof Δ (agrees g a).neg) : Proof Δ (claim a g g) := by
  let A := claim (rise a) (rise g) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.imp (.eq _ _) .falsum) (.eq _ _)) ?_ ?_
    · simp only [A,claim,agrees,found,after,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
      exact .conjIntro (move bad (walkZero headP g).symmEq) (startFit g)
    · simp only [A,claim,agrees,found,after,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (rise a) (rise g) (.var 0) (.logical (.premise .zero)))
  simpa only [A,claim,agrees,found,after,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim g h

def searchEq (g a : Term n) : Proof Δ (agrees g a) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have h := last (Δ := (agrees g a).neg :: Δ) a g (.logical (.premise .zero))
  exact .absurd (.impElim (nonempty (Proof.conjLeft h)) (finalZero g (Proof.conjRight h)))

end TreeScan.Orient
end TimeTravelZF.Aux.Replay.Numeric.Internal
