import TimeTravelZF.BoundaryPlanProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Source
open Target

def cell (x y : Term n) := Term.binary .nodeCode x y
def dot0 (N : Term n) := pair .one (pair .zero (pair N .zero))
def dot1 (N : Term n) := pair .one (pair .one (pair N (cell .zero .zero)))
def graph0 : Term n := pair .zero .zero
def graph1 : Term n := pair (cell (pair .zero .zero) .zero) .zero
def graph2 : Term n :=
  pair (cell (pair .zero .zero) (cell (pair .one .one) .zero)) (cell (pair .zero .one) .zero)
def body (N d g : Term n) := pair d (pair g (pair N .zero))
def page0 (N : Term n) := body N .zero graph0
def page1 (N : Term n) := body N (cell (dot0 N) .zero) graph1
def now (N : Term n) := body N (cell (dot0 N) (cell (dot1 N) .zero)) graph2
def initial (N : Term n) := pair (cell (page0 N) (cell (page1 N) .zero)) (now N)

private def build (op : Program 2) {f g : Program 1} {xs : Fin 1 → Term n}
    {x y : Term n} (l : Proof Δ (.eq (.app f xs) x)) (r : Proof Δ (.eq (.app g xs) y)) :
    Proof Δ (.eq (.app (op.apply₂ f g) xs) (.binary op x y)) := binaryComp op f g xs l r

def seed (N : Term n) : Proof Δ (.eq (.unary seedCode N) (initial N)) := by
  let xs : Fin 1 → Term n := Fin.cases N Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  have o := unaryComp .succ _ xs z
  have b : Proof Δ (.eq (.app (.proj 0) xs) N) := .equation (.proj 0 xs)
  have ctl := build .pairCode b z
  have d := build .pairCode o (build .pairCode z ctl)
  have e := build .pairCode o (build .pairCode o (build .pairCode b (build .nodeCode z z)))
  have empty := build .pairCode z z
  have g := build .pairCode (build .nodeCode empty z) z
  have f := build .pairCode (build .nodeCode empty (build .nodeCode (build .pairCode o o) z))
    (build .nodeCode (build .pairCode z o) z)
  have a := build .pairCode z (build .pairCode empty ctl)
  have u := build .pairCode (build .nodeCode d z) (build .pairCode g ctl)
  have v := build .pairCode (build .nodeCode d (build .nodeCode e z)) (build .pairCode f ctl)
  exact build .pairCode (build .nodeCode a (build .nodeCode u z)) v

end Source

def seedCheck (rel : Program 3) (N : Term n) :=
  Formula.eq (.ternary rel N (.unary .succ (Source.initial N)) (.unary .succ (Target.seeded N))) .one

def startOfSeed {rel : Program 3} (h : Proof Δ (seedCheck rel N)) :
    Proof Δ (linked rel N (boards.pairing.first N) (boards.beginAt N)) :=
  linkEq (mapOne .succ (Source.seed N)) (Target.seedEq N) (.conjIntro (.succNotZero _) h)

end TimeTravelZF.Inaccessible.Deduction
