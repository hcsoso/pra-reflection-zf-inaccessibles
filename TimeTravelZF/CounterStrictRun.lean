import TimeTravelZF.CounterStrict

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

def slots (x y : Term n) : Rename.Slots n
  | 0 => x
  | _+1 => y

def miss (x y : Term n) := Pattern.code (slots x y) Term.numeral (missing 1 true)
def index (x i : Term n) := Term.unary .succ (.binary .add x i)
def counter (x i : Term n) := miss x (index x i)

def fits (x y d : Term n) : Proof Δ (fitsAt d (miss x y)) :=
  Pattern.scope (slots x y) (missing 1 true) (m := 0) (by decide)
    (fun j h => False.elim (Nat.not_lt_zero j h))

def missEq (e : Proof Δ (.eq x y)) (f : Proof Δ (.eq i j)) :
    Proof Δ (.eq (miss x i) (miss y j)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (Numerals.joinEq (Conflict.byValue .one e)
      (Numerals.joinEq (Conflict.byValue .zero f) (.refl _))))

def counterEq (e : Proof Δ (.eq x y)) (f : Proof Δ (.eq i j)) :
    Proof Δ (.eq (counter x i) (counter y j)) :=
  missEq e (mapOne .succ (mapTwo .add e f))

def upEq (x y : Term n) (slot : Nat) :
    Proof Δ (.eq (miss x (.unary .succ (slots x y slot)))
      (Pattern.code (slots x y) Term.numeral (up slot))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (Numerals.joinEq (.refl _) (Numerals.joinEq (Conflict.succResult _ .zero) (.refl _))))

def initialScript (x : Term n) := (advance 0 false).compile (slots x x) Term.numeral
def nextScript (x i : Term n) := (advance 1 true).compile (slots x (index x i)) Term.numeral

def seed (x : Term n) :=
  Counter.join (Conflict.counter x) (Conflict.script x) (initialScript x).program
def cost (x : Term n) :=
  Term.unary .succ (.binary .add (Conflict.total x) (initialScript x).cost)

def baseRun (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (counter x .zero))) :
    Proof Δ (segment (seed x) d g b (cost x)) := by
  have fit := Conflict.fits (Δ := Δ) x d
  have e := (missEq (Δ := Δ) (.refl x) (mapOne .succ (addZero x))).eqTrans (upEq x x 0)
  have w := memTransport (.refl _) e.symmEq h
  exact cut fit (Conflict.refute _ (scopeCons fit sc) (presentHead _ _))
    ((initialScript x).run b (fun j e => False.elim (Nat.not_lt_zero j e))
      (scopeCons (negateFit fit) sc) (.cons (presentHead _ _) (.cons (presentTail _ w) .nil)))

def deeper (x i g : Term n) :=
  TreeScan.push (counter x i) (TreeScan.push (negCode (negCode (counter x i))) g)

def grow (x i q : Term n) := Counter.join (negCode (counter x i)) (nextScript x i).program
  (forceCode (counter x i) q)
def longer (x i t : Term n) := Term.unary .succ
  (.binary .add (nextScript x i).cost (.unary .succ t))

def growRun (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (counter x (.unary .succ i))))
    (sub : Proof Δ (segment q d (deeper x i g) b t)) :
    Proof Δ (segment (grow x i q) d g b (longer x i t)) := by
  have a := negateFit (fits (Δ := Δ) x (index x i) d)
  have e := (missEq (Δ := Δ) (.refl x) (mapOne .succ (addSucc x i))).eqTrans (upEq x (index x i) 1)
  have w := memTransport (.refl _) e.symmEq h
  exact cut a ((nextScript x i).run _ (fun j e => False.elim (Nat.not_lt_zero j e))
      (scopeCons a sc) (.cons (presentHead _ _) (.cons (presentTail _ w) .nil)))
    (double (scopeCons (negateFit a) sc) (presentHead _ _) sub)

end Strict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
