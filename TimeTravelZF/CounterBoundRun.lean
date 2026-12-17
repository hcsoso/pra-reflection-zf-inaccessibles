import TimeTravelZF.CounterBoundDescent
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

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

def slots (i : Term n) : Rename.Slots n := fun _ => i
def below (i : Term n) := Pattern.code (slots i) Term.numeral (belowAt 0)
def test (i : Term n) := Pattern.code (slots i) Term.numeral hit
def seed (n : Nat) := impossible.compile (slots (n := n) .zero) Term.numeral
def splitScript (i : Term n) := descend.compile (slots i) Term.numeral

def belowEq (e : Proof Δ (.eq i j)) : Proof Δ (.eq (below i) (below j)) :=
  mapTwo .nodeCode (.refl _) (Numerals.joinEq (Conflict.byValue .zero e) (.refl _))

def zeroEq : Proof Δ (.eq (below .zero) (Pattern.code (slots .zero) Term.numeral base)) :=
  mapTwo .nodeCode (.refl _) (Numerals.joinEq (Numerals.onZero .zero (.refl .zero)) (.refl _))

def stepEq (i : Term n) : Proof Δ (.eq (below (.unary .succ i))
    (Pattern.code (slots i) Term.numeral nextBound)) :=
  mapTwo .nodeCode (.refl _) (Numerals.joinEq (Conflict.succResult i .zero) (.refl _))

def baseRun (b : Term n) (cov : Clauses.Covers Δ d 1 Term.numeral)
    (sc : Proof Δ (inScope d g)) (h : Proof Δ (present g (below .zero))) :
    Proof Δ (segment (seed n).program d g b (seed n).cost) :=
  (seed n).run b cov sc (.cons (memTransport (.refl _) zeroEq.symmEq h) .nil)

def deeper (i g : Term n) := TreeScan.push (below i)
  (TreeScan.push (negCode (negCode (below i))) (TreeScan.push (negCode (test i)) g))

def tailCode (i q : Term n) := Counter.join (negCode (below i)) (splitScript i).program
  (forceCode (below i) q)
def tailCost (i t : Term n) := Term.unary .succ
  (.binary .add (splitScript i).cost (.unary .succ t))
def grow (i child q : Term n) := Counter.join (test i) child (tailCode i q)
def longer (i cost t : Term n) := Term.unary .succ (.binary .add cost (tailCost i t))

def descendRun (cov : Clauses.Covers Δ d 1 Term.numeral)
    (sc : Proof Δ (inScope d g)) (h : Proof Δ (present g (below (.unary .succ i))))
    (sub : Proof Δ (segment q d (deeper i g) b t)) :
    Proof Δ (segment (tailCode i q) d (TreeScan.push (negCode (test i)) g) b (tailCost i t)) := by
  have f := Pattern.scope (m := 1) (slots i) hit (by decide) cov
  have a := negateFit (Pattern.scope (m := 1) (slots i) (belowAt 0) (by decide) cov)
  have more := scopeCons (negateFit f) sc
  have w := memTransport (.refl _) (stepEq i).symmEq h
  exact cut a ((splitScript i).run _ cov (scopeCons a more)
    (.cons (presentHead _ _) (.cons (presentTail _ (presentHead _ _))
      (.cons (presentTail _ (presentTail _ w)) .nil))))
    (double (scopeCons (negateFit a) more) (presentHead _ _) sub)

/-- Both branches keep the same candidate at slot zero. When the
numeral test succeeds, the child may treat this candidate as input i. -/
def growRun (cov : Clauses.Covers Δ d 1 Term.numeral)
    (sc : Proof Δ (inScope d g)) (h : Proof Δ (present g (below (.unary .succ i))))
    (child : ∀ b', Proof Δ (inScope d (TreeScan.push (test i) g)) →
      Proof Δ (present (TreeScan.push (test i) g) (Numerals.num i)) →
      Proof Δ (segment x d (TreeScan.push (test i) g) b' y))
    (sub : Proof Δ (segment q d (deeper i g) b t)) :
    Proof Δ (segment (grow i x q) d g b (longer i y t)) := by
  have f : Proof Δ (fitsAt d (test i)) := Pattern.scope (m := 1) (slots i) hit (by decide) cov
  have eq : Proof Δ (.eq (Numerals.num i) (test i)) := Numerals.resultZero i
  have mem := memTransport (.refl (TreeScan.push (test i) g)) eq (presentHead _ _)
  exact cut f (child _ (scopeCons f sc) mem) (descendRun cov sc h sub)

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
