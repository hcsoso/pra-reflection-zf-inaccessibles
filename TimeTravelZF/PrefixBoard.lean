import TimeTravelZF.BatchLaw

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def prefixBoard (N t i : Term n) := whole N (.binary rebuild i t)

def wholeCongr (N : Term n) {t u : Term n} (e : Proof Δ (.eq t u)) :
    Proof Δ (.eq (whole N t) (whole N u)) :=
  mapTwo replayP (mapOne historyOf e) (.refl N)

def boardNext (N t i : Term n) : Proof Δ (.eq (prefixBoard N t (.unary .succ i))
    (.ternary tick N (prefixBoard N t i) (.binary readMove t i))) :=
  (wholeCongr N (rebuildNext i t)).eqTrans (replayCons _ _ _)

def tickZero (N m : Term n) : Proof Δ (.eq (.ternary tick N .zero m) .zero) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases .zero (Fin.cases m Fin.elim0))
  exact takeZero (.proj 1) (.zero 3) _ xs (.equation (.proj 1 xs)) (.equation (.zero xs))

def withinZero {i : Term n} (h : Proof Δ (lower .zero i)) : Proof Δ (.eq i .zero) :=
  ((mapTwo .add (.refl i) (zeroSub i)).eqTrans (addZero i)).symmEq.eqTrans h

def atBoundary {i j : Term n} (h : Proof Δ (lower (.unary .succ j) i))
    (e : Proof Δ (upper j i)) : Proof Δ (.eq i (.unary .succ j)) := by
  let d := Term.unary .pred (.binary .sub i j)
  have gap := (succAdd j d).eqTrans ((addSucc j d).symmEq.eqTrans e)
  have z := (mapTwo .sub (.refl _) gap.symmEq).eqTrans (subBound _ _)
  exact ((mapTwo .add (.refl i) z).eqTrans (addZero i)).symmEq.eqTrans h

def failureLaw (N t i j : Term n) :=
  Formula.imp (lower j i) (.imp (.eq (prefixBoard N t i) .zero) (.eq (prefixBoard N t j) .zero))

def failureBase (N t i : Term n) : Proof Δ (failureLaw N t i .zero) := by
  refine .impIntro (.impIntro ?_)
  let Γ := Formula.eq (prefixBoard N t i) .zero :: lower .zero i :: Δ
  have bound : Proof Γ (lower .zero i) := .logical (.premise (.succ .zero))
  exact (wholeCongr N (mapTwo rebuild (withinZero bound).symmEq (.refl t))).eqTrans
    (.logical (.premise .zero))

def failureStep (N t i j : Term n) : Proof Δ
    (.imp (failureLaw N t i j) (failureLaw N t i (.unary .succ j))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  let Γ := Formula.eq (prefixBoard N t i) .zero :: lower (.unary .succ j) i ::
    failureLaw N t i j :: Δ
  have ih : Proof Γ (failureLaw N t i j) := .logical (.premise (.succ (.succ .zero)))
  have fail : Proof Γ (.eq (prefixBoard N t i) .zero) := .logical (.premise .zero)
  have bound : Proof Γ (lower (.unary .succ j) i) := .logical (.premise (.succ .zero))
  refine casesOf (P := lower j i) (Q := upper j i) (Internal.compare j i) ?_ ?_
  · have old := Proof.impElim (Proof.impElim (PRA.under (lower j i) ih)
      (.logical (.premise .zero))) (PRA.under _ fail)
    exact (boardNext N t j).eqTrans ((mapThree tick (.refl N) old (.refl _)).eqTrans (tickZero _ _))
  · have e := atBoundary (PRA.under (upper j i) bound) (.logical (.premise .zero))
    exact (wholeCongr N (mapTwo rebuild e.symmEq (.refl t))).eqTrans (PRA.under _ fail)

def failurePersists (N t i j : Term n) : Proof Δ (failureLaw N t i j) := by
  let A := failureLaw (rise N) (rise t) (rise i) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A, failureLaw, prefixBoard, whole, lower, Formula.instantiate, Formula.subst,
      Term.subst_binary, Term.subst_unary, Term.subst_zero, dropRise, Term.subst, Fin.cases_zero]
      exact failureBase _ _ _
    · simp only [A, failureLaw, prefixBoard, whole, lower, atSuccessor, Formula.subst,
      Term.subst_binary, Term.subst_unary, Term.subst_zero, stepRise, Term.subst, Fin.cases_zero]
      exact failureStep _ _ _ _
  simpa only [A, failureLaw, prefixBoard, whole, lower, Formula.instantiate, Formula.subst,
      Term.subst_binary, Term.subst_unary, Term.subst_zero, dropRise, Term.subst, Fin.cases_zero] using
    Proof.allElim j h

def prefixSuccess (N t i : Term n) (ht : Proof Δ (good t))
    (bound : Proof Δ (lower (.unary Lists.size t) i))
    (ok : Proof Δ (Formula.eq (whole N t) .zero).neg) :
    Proof Δ (Formula.eq (prefixBoard N t i) .zero).neg := by
  have h := Proof.impElim (failurePersists N t i _) bound
  refine .impIntro (.impElim (PRA.under _ ok) ?_)
  exact (PRA.under _ (wholeCongr N ht).symmEq).eqTrans
    (.impElim (PRA.under _ h) (.logical (.premise .zero)))

end TimeTravelZF.Aux.Replay.Numeric.Internal
