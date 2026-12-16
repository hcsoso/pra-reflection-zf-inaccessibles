import TimeTravelZF.MatrixAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Clauses
open Script.Scan Lowering Single ZF.Bisimulation
open Rename (shapeTerm)
open Source.Clause (renderP specialize clashes useClause)

variable {q : Program 3} {x y a b g d l r : Term n}
variable {xs : Fin 2 → Term n} {p c u : Program 2} {k m : Nat} {v : Rename.Slots n} {D : ZF.Formula}

def width (v : Rename.Slots n) : Nat → Term n
  | 0 => .zero
  | i+1 => larger (width v i) (.unary .succ (v i))

def Covers (Δ : List (Formula n)) (d : Term n) (m : Nat) (v : Rename.Slots n) :=
  ∀ i, i < m → Proof Δ (Internal.lower d (.unary .succ (v i)))

def covers (v : Rename.Slots n) (m : Nat) : Covers Δ (width v m) m v := by
  intro i hi
  match m with
  | 0 => exact False.elim (by omega)
  | k+1 =>
    have h := maxBounds (Δ := Δ) (width v k) (.unary .succ (v k))
    by_cases e : i = k
    · subst i
      exact .conjRight h
    · exact extendBound (.conjLeft h) (covers v k i (by omega))
termination_by structural m

def Covers.more (h : Covers Δ d m v) : Covers Δ (.unary .succ d) (m+1) (Rename.extend v) := by
  intro i hi
  match i with
  | 0 => exact incBound (fitOfGap (zeroAdd d))
  | j+1 => exact incBound (h j (Nat.lt_of_succ_lt_succ hi))

def atomScope (j : Nat) (lt : j < 2) (ha : Proof Δ (Internal.lower d (.unary .succ a)))
    (hb : Proof Δ (Internal.lower d (.unary .succ b))) :
    Proof Δ (fitsAt d (joinCode j a b)) := by
  have live := positiveOf (extendBound ha (incBound (fitOfGap (zeroAdd a))))
  have old := Proof.impElim (zeroCases _) live
  have wa := Inst.strip (replaceBound old (.refl _) ha)
  have wb := Inst.strip (replaceBound old (.refl _) hb)
  have bound := replaceBound old.symmEq (.refl _) (incBound (capMax wa wb))
  exact liveEq (scopeOpen d _ _ (atomArity j lt a b)).symmEq
    (scopedBy (.succNotZero _) (incBound bound))

def scope {m : Nat} {v : Rename.Slots n} {d : Term n} (D : ZF.Formula) (sc : D.Scoped m) (h : Covers Δ d m v) :
    Proof Δ (fitsAt d (shapeTerm 0 v D)) := by
  match D with
  | .eq i j =>
    have w := (ZF.Formula.scoped_eq _ _ _).mp sc
    exact atomScope 0 (by decide) (h i w.1) (h j w.2)
  | .mem i j =>
    have w := (ZF.Formula.scoped_mem _ _ _).mp sc
    exact atomScope 1 (by decide) (h i w.1) (h j w.2)
  | .neg A => exact liveEq (negScope _ _).symmEq (scope A ((ZF.Formula.scoped_neg _ _).mp sc) h)
  | .conj A B =>
    have w := (ZF.Formula.scoped_conj _ _ _).mp sc
    exact formJoin (scope A w.1 h) (scope B w.2 h)
  | .ex A => exact formExists (scope A ((ZF.Formula.scoped_ex _ _).mp sc) h.more)
termination_by structural D

def slots (a x : Term n) (v : Rename.Slots n) (m : Nat) :
    Rename.Matches Δ instantiateIndex a (Rename.key a x) (m+1) (Rename.extend v) (ZF.push x v) := by
  intro i _
  match i with
  | 0 =>
    exact (Rename.startAction _ _ _ .zero).eqTrans
      ((Inst.indexEq _ _).eqTrans (zeroBranch _ _))
  | j+1 =>
    exact (Rename.startAction _ _ _ (.unary .succ (v j))).eqTrans
      ((Inst.indexEq _ _).eqTrans ((succBranch _ _ _).eqTrans (predSucc _)))

def substitute (D : ZF.Formula) (sc : D.Scoped (m+1)) (v : Rename.Slots n) (x : Term n) :
    Proof Δ (.eq (Compare.inst (shapeTerm 0 (Rename.extend v) D) x)
      (shapeTerm 0 (ZF.push x v) D)) := by
  let a := shapeTerm 0 (Rename.extend v) D
  exact (Rename.launch instantiateIndex a x).eqTrans
    ((Rename.pureAction instantiateIndex).onTemplate D sc (Rename.initial a x) (slots a x v m))

end TreeScan.Clauses
end TimeTravelZF.Aux.Replay.Numeric.Internal
