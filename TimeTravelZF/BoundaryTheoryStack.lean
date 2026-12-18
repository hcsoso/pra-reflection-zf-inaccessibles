import TimeTravelZF.BoundaryTheoryReflection
import TimeTravelZF.BoundaryBase

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script TreeScan
variable {n : Nat} {Δ : List (Formula n)}

def context : Nat → Term n
  | 0 => .zero
  | k+1 => .binary .nodeCode (Rename.shapeTerm 0 Term.numeral (.ex (ZF.Boundary.tower k))) .zero

def initialDenial (k : Nat) (a : Term n) :=
  Term.binary .nodeCode (.binary .nodeCode (.unary .succ .one) a) (context k)

def rootsOne (k : Nat) (xs : Fin 1 → Term n) :
    Proof Δ (.eq (.app (roots 1 k) xs) (context k)) := by
  cases k with
  | zero => exact .equation (.zero xs)
  | succ k =>
    exact binaryComp .nodeCode _ _ xs
      (Rename.fixedSyntax xs (.ex (ZF.Boundary.tower k))) (.equation (.zero xs))

def rootsTwo (k : Nat) (xs : Fin 2 → Term n) :
    Proof Δ (.eq (.app (roots 2 k) xs) (context k)) := by
  cases k with
  | zero => exact .equation (.zero xs)
  | succ k =>
    exact binaryComp .nodeCode _ _ xs
      (Clauses.fixedSyntax xs (.ex (ZF.Boundary.tower k))) (.equation (.zero xs))

def contradictionEnd (k : Nat) (p : Term n) (h : Proof Δ (.eq (.unary (refute k) p) .one)) :
    Proof Δ (.eq (.binary (scriptRun rules) p (firstState p (context k))) .one) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have eq := binaryComp (Δ := Δ) run (.proj 0) _ xs (.equation (.proj 0 xs)) (rootsOne k xs)
  exact endState _ _ _ (eq.symmEq.eqTrans h)

def conclusionEnd (k : Nat) (p a : Term n) (h : Proof Δ (.eq (.binary (check k) p a) .one)) :
    Proof Δ (.conj (Formula.eq (.binary scopedZF .zero a) .zero).neg
      (.eq (.binary (scriptRun rules) p (firstState p (initialDenial k a))) .one)) := by
  cases k with
  | zero => exact proofEnd p a h
  | succ k =>
    let xs : Fin 2 → Term n := Fin.cases p (Fin.cases a Fin.elim0)
    have ha : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
    have den : Proof Δ (.eq (.app (denial (k+1)) xs) (initialDenial (k+1) a)) :=
      binaryComp .nodeCode _ _ xs (binaryComp .nodeCode _ _ xs (numeralEquation xs 2) ha)
        (rootsTwo _ xs)
    have e : Proof Δ (.eq (.binary (check (k+1)) p a)
        (.ternary .ifZero (.binary scopedZF .zero a) .zero
          (.binary run p (initialDenial (k+1) a)))) :=
      ternaryComp .ifZero _ (.zero 2) _ xs
        (binaryComp scopedZF (.zero 2) _ xs (.equation (.zero xs)) ha) (.equation (.zero xs))
        (binaryComp run (.proj 0) _ xs (.equation (.proj 0 xs)) den)
    have ok := skipZero (e.symmEq.eqTrans h)
    exact .conjIntro (.conjLeft ok) (endState _ _ _ (.conjRight ok))

noncomputable def zeroConsistency : Stopping.WithStop (game 0) (consistency 0) :=
  Deduction.Base.consistency

noncomputable def zeroPiOne {k : Nat} {δ : Signed.Formula} (r : Nat)
    (h : Script.Counter.Evaluation.Graph.Bounded.Matrix δ) (ok : (ZFReduction.Prefix.all r δ).arity ≤ k) :
    Stopping.WithStop (game 0) (reflection 0 k (ZFReduction.Prefix.all r δ)) :=
  Deduction.Base.reflectPiOne r h ok

end TimeTravelZF.Inaccessible.Theory
