import TimeTravelZF.TapeDrop

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def withinOf {s i d : Term n} (h : Proof Δ (.eq (.binary .add i d) s)) :
    Proof Δ (lower s i) :=
  (mapTwo .add (.refl i) ((mapTwo .sub h.symmEq (.refl i)).eqTrans (cancelFirst i d))).eqTrans h

def withinSelf (s : Term n) : Proof Δ (lower s s) := withinOf (addZero s)

def withinPrev {s i : Term n} (h : Proof Δ (lower s (.unary .succ i))) :
    Proof Δ (lower s i) := by
  let d := Term.binary .sub s (.unary .succ i)
  exact withinOf ((addSucc i d).eqTrans ((succAdd i d).symmEq.eqTrans h))

def withinNext {s i : Term n} (h : Proof Δ (lower s i)) :
    Proof Δ (lower (.unary .succ s) i) :=
  withinOf ((addSucc i (.binary .sub s i)).eqTrans (mapOne .succ h))

def readOld (x t i : Term n) (h : Proof Δ (lower (.unary Lists.size t) (.unary .succ i))) :
    Proof Δ (.eq (.binary readMove (.binary .nodeCode x t) i) (.binary readMove t i)) := by
  let s := Term.unary Lists.size t
  let d := Term.binary .sub s (.unary .succ i)
  have e := (addSucc (Δ := Δ) i d).eqTrans ((succAdd i d).symmEq.eqTrans h)
  have old := (mapTwo .sub e.symmEq (.refl i)).eqTrans (cancelFirst i _)
  have hnew := (sizeCons (Δ := Δ) x t).eqTrans
    ((mapOne .succ e.symmEq).eqTrans (addSucc i _).symmEq)
  have cur := (mapTwo .sub hnew (.refl i)).eqTrans (cancelFirst i _)
  have prev := (mapOne .pred old).eqTrans (predSucc _)
  have now := (mapOne .pred cur).eqTrans (predSucc _)
  have same := (mapTwo Lists.drop now (.refl (.binary .nodeCode x t))).eqTrans
    ((dropCons d x t).eqTrans (mapTwo Lists.drop prev (.refl t)).symmEq)
  exact (readMoveOpen _ _).eqTrans ((mapOne .pred (lookupSame same)).eqTrans
    (readMoveOpen t i).symmEq)

def rebuildStep : Program 3 :=
  nodeCode.apply₂ (readMove.apply₂ (.proj 2) (.proj 0)) (.proj 1)
def rebuild : Program 2 := .recNat (.zero 1) rebuildStep
def good (t : Term n) := Formula.eq (.binary rebuild (.unary Lists.size t) t) t

def rebuildZero (t : Term n) : Proof Δ (.eq (.binary rebuild .zero t) .zero) :=
  nilBase t rebuildStep

def rebuildNext (i t : Term n) :
    Proof Δ (.eq (.binary rebuild (.unary .succ i) t)
      (.binary .nodeCode (.binary readMove t i) (.binary rebuild i t))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary rebuild i t) (Fin.cases t Fin.elim0))
  exact (recStep i t (.zero 1) rebuildStep).eqTrans
    (binaryComp .nodeCode _ (.proj 1) xs
      (binaryComp readMove (.proj 2) (.proj 0) xs (.equation (.proj 2 xs)) (.equation (.proj 0 xs)))
      (.equation (.proj 1 xs)))

def stable (x t j : Term n) :=
  Formula.imp (lower (.unary Lists.size t) j)
    (.eq (.binary rebuild j (.binary .nodeCode x t)) (.binary rebuild j t))

def stableStep (x t i : Term n) :
    Proof Δ (.imp (stable x t i) (stable x t (.unary .succ i))) := by
  refine .impIntro (.impIntro ?_)
  let Γ := lower (.unary Lists.size t) (.unary .succ i) :: stable x t i :: Δ
  have bound : Proof Γ (lower (.unary Lists.size t) (.unary .succ i)) := .logical (.premise .zero)
  have ih : Proof Γ (stable x t i) := .logical (.premise (.succ .zero))
  exact (rebuildNext _ _).eqTrans ((mapTwo .nodeCode (readOld _ _ _ bound)
    (.impElim ih (withinPrev bound))).eqTrans (rebuildNext _ _).symmEq)

def rebuildStable (x t j : Term n) : Proof Δ (stable x t j) := by
  let A := stable (rise x) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A, stable, lower, Formula.instantiate, Formula.subst, Term.subst_binary,
        Term.subst_unary, dropRise, Term.subst, Fin.cases_zero]
      exact .impIntro ((rebuildZero _).eqTrans (rebuildZero _).symmEq)
    · simp only [A, stable, lower, atSuccessor, Formula.subst, Term.subst_binary,
        Term.subst_unary, stepRise, Term.subst, Fin.cases_zero]
      exact stableStep _ _ _
  simpa only [A, stable, lower, Formula.instantiate, Formula.subst, Term.subst_binary,
    Term.subst_unary, dropRise, Term.subst, Fin.cases_zero] using Proof.allElim j h

def goodNil : Proof Δ (good .zero) :=
  (mapTwo rebuild sizeNil (.refl _)).eqTrans (rebuildZero _)

def goodCons (x t : Term n) (h : Proof Δ (good t)) : Proof Δ (good (.binary .nodeCode x t)) := by
  have old := Proof.impElim (rebuildStable (Δ := Δ) x t _) (withinSelf _)
  exact (mapTwo rebuild (sizeCons x t) (.refl _)).eqTrans ((rebuildNext _ _).eqTrans
    (mapTwo .nodeCode (readLast _ _) (old.eqTrans h)))

end TimeTravelZF.Aux.Replay.Numeric.Internal
