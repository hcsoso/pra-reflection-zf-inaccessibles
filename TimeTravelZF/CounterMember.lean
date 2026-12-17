import TimeTravelZF.CounterStrictIteration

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

namespace Strict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h r : Term n}

variable {u v : Nat}

def gap (x y : Term n) := Term.binary .sub y (.unary .succ x)

def recover (h : Proof Δ (nonzeroTerm (.binary .sub y x))) :
    Proof Δ (.eq (index x (gap x y)) y) :=
  (succAdd x (gap x y)).symmEq.eqTrans (bigger h)

def lastScript (hu : u < m) (hv : v < m) (x y : Term n) :=
  (finish hu hv).compile (slots x y) Term.numeral

def proveMem (hu : u < m) (hv : v < m) (x y : Term n) :=
  Counter.join (miss x y) (script x (gap x y)) (lastScript hu hv x y).program
def memCost (hu : u < m) (hv : v < m) (x y : Term n) :=
  Term.unary .succ (.binary .add (total x (gap x y)) (lastScript hu hv x y).cost)

def memberRun (hu : u < m) (hv : v < m) (b : Term n)
    (cover : Clauses.Covers Δ d m Term.numeral) (scope : Proof Δ (inScope d g))
    (a : Proof Δ (present g (Numerals.result x (.numeral u))))
    (c : Proof Δ (present g (Numerals.result y (.numeral v))))
    (e : Proof Δ (nonzeroTerm (.binary .sub y x)))
    (bad : Proof Δ (present g (negCode (atomCode (.mem u v))))) :
    Proof Δ (segment (proveMem hu hv x y) d g b (memCost hu hv x y)) := by
  have ready := fits (Δ := Δ) x y d
  have h : Proof Δ (present (TreeScan.push (miss x y) g) (counter x (gap x y))) :=
    memTransport (.refl _) (missEq (.refl x) (recover e)) (presentHead _ _)
  exact cut ready (refute _ (scopeCons ready scope) h)
    ((lastScript hu hv x y).run b cover (scopeCons (negateFit ready) scope)
      (.cons (presentHead _ _) (.cons (presentTail _ a)
        (.cons (presentTail _ c) (.cons (presentTail _ bad) .nil)))))

end Strict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
