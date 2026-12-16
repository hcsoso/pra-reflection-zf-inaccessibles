import TimeTravelZF.SourceStrategy
import TimeTravelZF.MinimumEquations
import TimeTravelZF.ScheduleEquations

/-! Open deductions in the PRA calculus. No evaluation of the move
generator is needed at the empty history, even for a variable budget. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n k : Nat} {Δ : List (Formula n)}

def zeroBranch (a b : Term n) :
    Proof Δ (.eq (.ternary .ifZero .zero a b) a) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  exact Proof.eqTrans (.equation (.recZero (.proj 0) (.proj 3) xs)) (.equation (.proj 0 xs))

def succBranch (i a b : Term n) :
    Proof Δ (.eq (.ternary .ifZero (.unary .succ i) a b) b) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  let ys : Fin 4 → Term n := Fin.cases i (Fin.cases (.ternary .ifZero i a b) xs)
  exact Proof.eqTrans (.equation (.recSucc (.proj 0) (.proj 3) xs i)) (.equation (.proj 3 ys))

def takeZero (x a b : Program k) (xs : Fin k → Term n) {u : Term n}
    (hx : Proof Δ (.eq (.app x xs) .zero)) (ha : Proof Δ (.eq (.app a xs) u)) :
    Proof Δ (.eq (.app (ifZero.apply₃ x a b) xs) u) :=
  (ternaryComp .ifZero x a b xs hx ha (.refl _)).eqTrans (zeroBranch _ _)

def takeSucc (x a b : Program k) (xs : Fin k → Term n) {i u : Term n}
    (hx : Proof Δ (.eq (.app x xs) (.unary .succ i))) (hb : Proof Δ (.eq (.app b xs) u)) :
    Proof Δ (.eq (.app (ifZero.apply₃ x a b) xs) u) :=
  (ternaryComp .ifZero x a b xs hx (.refl _) hb).eqTrans (succBranch _ _ _)

def entryBase (seed : Program 1) (other : Program 3) (t tab : Term n) :
    let N := Term.unary .succ t
    let base := ifZero.apply₃ (.proj 2 : Program 3) (constNat 3 0)
      (succ.apply₁ (seed.apply₁ (.proj 2)))
    Proof Δ (.eq (.ternary (ifZero.apply₃ (.proj 0) base other) .zero tab N)
      (.unary .succ (.unary seed N))) := by
  let xs : Fin 3 → Term n := Fin.cases .zero (Fin.cases tab (Fin.cases (.unary .succ t) Fin.elim0))
  refine takeZero _ _ _ xs (.equation (.proj 0 xs)) ?_
  refine takeSucc _ _ _ xs (i := t) (.equation (.proj 2 xs)) ?_
  exact unaryComp .succ _ xs (unaryComp seed (.proj 2) xs (.equation (.proj 2 xs)))

def courseEquation (step : Program 3) (h N : Term n) :
    Proof Δ (.eq (.binary (paramCourse step) h N)
      (.ternary step h (.binary (paramTable step) h N) N)) := by
  let xs : Fin 2 → Term n := Fin.cases h (Fin.cases N Fin.elim0)
  exact ternaryComp step (.proj 0) (paramTable step) (.proj 1) xs
    (.equation (.proj 0 xs)) (.refl _) (.equation (.proj 1 xs))

def replayBase (seed : Program 1) (d t : Program 3) (b : Term n) :
    let N := Term.unary .succ b
    Proof Δ (.eq (.binary (Program.Replay.replay seed d t) .zero N)
      (.unary .succ (.unary seed N))) := by
  let N := Term.unary .succ b
  let i : Program 3 := .proj 0
  let prev := pred.apply₁ i
  let state := readTable.apply₃ i (.proj 1) (leftCode.apply₁ prev)
  let other := (Program.Replay.advance d t).apply₃ (.proj 2) state (rightCode.apply₁ prev)
  exact (courseEquation (Program.Replay.entry seed d t) .zero N).eqTrans
    (entryBase seed other b _)

def legalPositive (replay : Program 2) (N H state : Term n)
    (h : Proof Δ (.eq (.binary replay H N) (.unary .succ state))) :
    let test := ifZero.apply₃ (replay.apply₂ (.proj 1) (.proj 0)) (constNat 2 0) (constNat 2 1)
    Proof Δ (.eq (.binary test N H) .one) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases H Fin.elim0)
  refine takeSucc _ _ _ xs (i := state) ?_ (numeralEquation xs 1)
  exact (binaryComp replay (.proj 1) (.proj 0) xs
    (.equation (.proj 1 xs)) (.equation (.proj 0 xs))).eqTrans h

def legalEmpty (seed : Program 1) (d t : Program 3) (b : Term n) :
    Proof Δ (.eq (.binary (Program.Replay.legal seed d t) (.unary .succ b) .zero) .one) :=
  legalPositive _ _ _ _ (replayBase seed d t b)

def legalStart (seed : Program 1) (d t f : Program 3) (b p : Term n) :
    Proof Δ (.eq (.binary (Program.Replay.legal seed d t) (.unary .succ b)
      (historyTerm .zero (.unary .succ b) p .nodeCode f)) .one) := by
  let N := Term.unary .succ b
  let H := historyTerm .zero N p .nodeCode f
  let test := Program.Replay.legal seed d t
  have h : Proof Δ (.eq (.binary test N H) (.binary test N .zero)) := by
    refine Proof.replaceArgs (f := test) (xs := Fin.cases N (Fin.cases H Fin.elim0))
      (ys := Fin.cases N (Fin.cases .zero Fin.elim0)) (.refl _) ?_
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    · exact .refl _
    · exact historyBase N p .nodeCode f
  exact h.eqTrans (legalEmpty seed d t b)

end TimeTravelZF.Aux.Replay.Numeric.Internal
