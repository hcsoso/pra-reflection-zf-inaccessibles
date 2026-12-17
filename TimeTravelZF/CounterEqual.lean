import TimeTravelZF.CounterUniqueness

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

namespace Conflict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h : Term n}

variable {u v : Nat}

def byValue (x : Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (Numerals.result i x) (Numerals.result j x)) :=
  mapThree .ifZero e (.refl _) (mapTwo .nodeCode (.refl _)
    (Numerals.joinEq (mapOne numeralZF (mapOne .pred e)) (.refl _)))

def conclude (hu : u < m) (hv : v < m) :
    Derives m [prev.neg,.value 0 u,.value 0 v,(Pattern.eq u v).neg] :=
  agree hu hv (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.head _)
    (.clash (.eq u v) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def finish (hu : u < m) (hv : v < m) (i : Term n) :=
  (conclude hu hv).compile (fun _ => i) Term.numeral

def proveEq (hu : u < m) (hv : v < m) (i : Term n) :=
  Counter.join (counter i) (script i) (finish hu hv i).program

def eqCost (hu : u < m) (hv : v < m) (i : Term n) :=
  Term.unary .succ (.binary .add (total i) (finish hu hv i).cost)

def equalRun (hu : u < m) (hv : v < m) (b : Term n)
    (cover : Clauses.Covers Δ d m Term.numeral) (scope : Proof Δ (inScope d g))
    (a : Proof Δ (present g (Numerals.result i (.numeral u))))
    (c : Proof Δ (present g (Numerals.result j (.numeral v))))
    (e : Proof Δ (.eq i j))
    (bad : Proof Δ (present g (negCode (atomCode (.eq u v))))) :
    Proof Δ (segment (proveEq hu hv i) d g b (eqCost hu hv i)) := by
  have ready := fits (Δ := Δ) i d
  have c' := memTransport (.refl _) (byValue _ e) c
  exact cut ready (refute _ (scopeCons ready scope) (presentHead _ _))
    ((finish hu hv i).run b cover (scopeCons (negateFit ready) scope)
      (.cons (presentHead _ _) (.cons (presentTail _ a)
        (.cons (presentTail _ c') (.cons (presentTail _ bad) .nil)))))

def read (env : Environment Δ xs d g) (hu : u < xs.length) :
    Proof Δ (present g (Numerals.result (xs.getD u .zero) (.numeral u))) :=
  env.values u _ (by simp [List.getD,List.getElem?_eq_getElem hu])

def forwardEq (hu : u < m) (hv : v < m) :=
  (Relation.forward false hu hv).compile (n := n) Term.numeral Term.numeral

def translatedProgram (hu : u < m) (hv : v < m) (i : Term n) :=
  Counter.join (atomCode (.eq u v)) (forwardEq (n := n) hu hv).program (proveEq hu hv i)

def translatedCost (hu : u < m) (hv : v < m) (i : Term n) :=
  Term.unary .succ (.binary .add (forwardEq (n := n) hu hv).cost (eqCost hu hv i))

def translatedRun (hu : u < xs.length) (hv : v < xs.length) (b : Term n)
    (env : Environment Δ xs d g)
    (e : Proof Δ (.eq (xs.getD u .zero) (xs.getD v .zero)))
    (bad : Proof Δ (present g (negCode (matrixCode xs.length (.atom (.eq (.var u) (.var v))))))) :
    Proof Δ (segment
      (translatedProgram (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) (xs.getD u .zero)) d g b
      (translatedCost (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) (xs.getD u .zero))) := by
  have iu := Nat.lt_succ_of_lt hu
  have iv := Nat.lt_succ_of_lt hv
  have fit := Pattern.scope Term.numeral (.eq u v) (by simp only [Pattern.width]; omega) env.cover
  exact cut fit
    ((forwardEq iu iv).run _ env.cover (env.add fit).scope
      (.cons (presentHead _ _) (.cons (presentTail _ bad) .nil)))
    (equalRun iu iv b env.cover (env.add (negateFit fit)).scope
      (presentTail _ (read env hu)) (presentTail _ (read env hv)) e (presentHead _ _))

end Conflict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
