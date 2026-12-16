import TimeTravelZF.OrientSelect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Orient
open Script.Scan Lowering Single ZF.Bisimulation

variable {m : Nat} {xs : Fin m → Term n} {u v p f : Program m}
variable {q : Program 3} {x y a b g d l r : Term n}

def miss (ne : Proof Δ (Formula.eq x y).neg) (b : Term n) :
    Proof Δ (.eq (compareHead x y b) b) := by
  let z := Term.binary .sub y x
  refine split (.eq z .zero) ?_ ?_
  · have live : Proof (.eq z .zero :: Δ) (nonzeroTerm (.binary .sub x y)) :=
      .impIntro (.impElim (PRA.under _ (PRA.under _ ne))
        (bothSubZero assumeEq (.logical (.premise (.succ .zero)))))
    exact (mapThree .ifZero assumeEq
      ((mapThree .ifZero (.impElim (zeroCases _) live) (.refl .one) (.refl b)).eqTrans
        (succBranch _ _ _)) (.refl b)).eqTrans (zeroBranch _ _)
  · have h : Proof ((Formula.eq z .zero).neg :: Δ) (nonzeroTerm z) := .logical (.premise .zero)
    exact (mapThree .ifZero (.impElim (zeroCases _) h) (.refl _) (.refl b)).eqTrans (succBranch _ _ _)

def scanHead : Program 3 := ifOne (equalP (.proj 0) (.proj 2)) (constNat 3 1) (.proj 1)
def found (g a : Term n) := Term.binary Source.Clause.search g a
def agrees (g a : Term n) := Formula.eq (found g a) (.binary .contextMember g a)

def empty (a : Term n) : Proof Δ (agrees .zero a) :=
  (foldNil (constNat 1 0) scanHead a).eqTrans
    ((numeralEquation (Fin.cases a Fin.elim0) 0).eqTrans (memberNil a).symmEq)

def cons (x : Term n) (prev : Proof Δ (agrees g a)) : Proof Δ (agrees (push x g) a) := by
  let xs := input x (found g a) a
  have u : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have v : Proof Δ (.eq (.app (.proj 2) xs) a) := .equation (.proj 2 xs)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (found g a)) := .equation (.proj 1 xs)
  refine (foldCons (constNat 1 0) scanHead x g a).eqTrans ?_
  refine split (.eq x a) ?_ ?_
  · have e : Proof (.eq x a :: Δ) (.eq x a) := assumeEq
    exact (selectYes (v := .proj 1) (equalYes ((PRA.under _ u).eqTrans e) (PRA.under _ v))
      (numeralEquation xs 1)).eqTrans
      (memTransport (.refl _) e.symmEq (presentHead x g)).symmEq
  · have ne : Proof ((Formula.eq x a).neg :: Δ) (Formula.eq x a).neg := .logical (.premise .zero)
    exact (selectNo (u := constNat 3 1) (equalNo (PRA.under _ u) (PRA.under _ v) ne)
      (PRA.under _ (p.eqTrans prev))).eqTrans ((memberCons x g a).eqTrans (miss ne _)).symmEq

end TreeScan.Orient
end TimeTravelZF.Aux.Replay.Numeric.Internal
