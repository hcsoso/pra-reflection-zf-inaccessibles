import TimeTravelZF.CounterConflict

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
open Template Numerals
variable {i j : Term n}

def shell (a b : Term n) := existsCode (existsCode (sourceJoin a
  (sourceJoin b (negCode (joinCode 0 .one .zero)))))

theorem unfoldCounter (i : Term n) :
    counter i = shell (result i .one) (result i .zero) := rfl

def underShell (e : Proof Δ (.eq x y)) (f : Proof Δ (.eq a l)) :
    Proof Δ (.eq (shell x a) (shell y l)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (joinEq e (joinEq f (.refl _))))

def baseCode : Proof Δ (.eq (counter .zero) (atomCode (pair Extension.empty))) :=
  underShell (onZero .one (.refl .zero)) (onZero .zero (.refl .zero))

def succResult (i x : Term n) :
    Proof Δ (.eq (result (.unary .succ i) x) (block (result i .zero) (relAt x))) :=
  (onSucc x (.refl (.unary .succ i))).eqTrans
    (mapTwo .nodeCode (.refl _) (joinEq
      ((mapOne numeralZF (predSucc i)).eqTrans (resultZero i)) (.refl _)))

def stepCode (i : Term n) :
    Proof Δ (.eq (counter (.unary .succ i)) (Pattern.code (fun _ => i) Term.numeral next)) :=
  underShell (succResult i .one) (succResult i .zero)

def fits (i d : Term n) : Proof Δ (fitsAt d (counter i)) :=
  Pattern.scope (fun _ => i) prev (m := 0) (by decide)
    (fun j h => False.elim (Nat.not_lt_zero j h))

def deeper (i g : Term n) :=
  TreeScan.push (counter i) (TreeScan.push (negCode (negCode (counter i))) g)

def grow (i q : Term n) := Counter.join (negCode (counter i)) (nextScript i).program
  (forceCode (counter i) q)
def longer (i t : Term n) := Term.unary .succ
  (.binary .add (nextScript i).cost (.unary .succ t))

def baseRun (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (counter .zero))) :
    Proof Δ (segment (initialScript n).program d g b (initialScript n).cost) :=
  beginRun b sc (memTransport (.refl _) baseCode.symmEq h)

def growRun (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (counter (.unary .succ i))))
    (sub : Proof Δ (segment q d (deeper i g) b t)) :
    Proof Δ (segment (grow i q) d g b (longer i t)) := by
  have a := negateFit (fits (Δ := Δ) i d)
  have w := memTransport (.refl _) (stepCode i).symmEq h
  exact cut a (advanceRun _ i (scopeCons a sc) (presentHead _ _) (presentTail _ w))
    (double (scopeCons (negateFit a) sc) (presentHead _ _) sub)

end Conflict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
