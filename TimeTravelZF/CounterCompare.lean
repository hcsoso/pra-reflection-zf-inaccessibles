import TimeTravelZF.CounterBoolean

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

def atomCode (A : Pattern) : Term n := Pattern.code Term.numeral Term.numeral A

/-- Transfer a signed test across a pair of fixed logical implications.
The cut on the direct test runs the two scripts in opposite orders. -/
def transfer {A B : Pattern} (fit : A.width ≤ xs.length+1)
    (forward : Derives (xs.length+1) [A, B.neg])
    (backward : Derives (xs.length+1) [A.neg, B])
    (c : Checks xs P (atomCode A)) : Checks xs P (atomCode B) :=
  let f := forward.compile (n := n) Term.numeral Term.numeral
  let r := backward.compile (n := n) Term.numeral Term.numeral
  { decision := c.decision
    yesCode := Counter.join (atomCode A) f.program c.yesCode
    noCode := Counter.join (atomCode A) c.noCode r.program
    yesCost := .unary .succ (.binary .add f.cost c.yesCost)
    noCost := .unary .succ (.binary .add c.noCost r.cost)
    positive := fun b env ok mem => by
      have h := Pattern.scope Term.numeral A fit env.cover
      exact cut h
        (f.run _ env.cover (env.add h).scope
          (.cons (presentHead _ _) (.cons (presentTail _ mem) .nil)))
        (c.positive b (env.add (negateFit h)) ok (presentHead _ _))
    negative := fun b env bad mem => by
      have h := Pattern.scope Term.numeral A fit env.cover
      exact cut h (c.negative _ (env.add h) bad (presentHead _ _))
        (r.run b env.cover (env.add (negateFit h)).scope
          (.cons (presentHead _ _) (.cons (presentTail _ mem) .nil))) }

namespace Relation

def rel (lt : Bool) (i j : Nat) : Pattern := if lt then .mem i j else .eq i j
def body (lt : Bool) (i j : Nat) : Pattern :=
  .conj (.eq 1 (i+2)) (.conj (.eq 0 (j+2)) (rel lt 1 0))

variable {m i j : Nat}

def forward (lt : Bool) (hi : i < m) (hj : j < m) :
    Derives m [rel lt i j, (body lt i j).ex.ex.neg] := by
  refine .instanceAt (body lt i j).ex i hi (by exact .tail _ (.head _)) ?_
  let a := Pattern.conj (.eq (i+1) (i+1)) (.conj (.eq 0 (j+1)) (rel lt (i+1) 0))
  have h : a.ex.neg = ((body lt i j).ex.plug i).neg := by cases lt <;> rfl
  refine .instanceAt a j hj (h ▸ List.Mem.head _ ) ?_
  have e : a.plug j = Pattern.conj (.eq i i) (.conj (.eq j j) (rel lt i j)) := by
    cases lt <;> rfl
  rw [e]
  refine .split _ _ (.head _) (.refl i (.head _)) ?_
  refine .split _ _ (.head _) (.refl j (.head _)) ?_
  exact .clash (rel lt i j) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)

theorem size (lt : Bool) (i j : Nat) : (rel lt i j).width = max (i+1) (j+1) := by
  cases lt <;> rfl

def backward (lt : Bool) (hi : i < m) (_hj : j < m) :
    Derives m [(rel lt i j).neg, (body lt i j).ex.ex] := by
  refine .witness (body lt i j).ex (.tail _ (.head _)) ?_
  refine .witness (body lt i j) (.head _) ?_
  refine .unpack (.eq 1 (i+2)) (.conj (.eq 0 (j+2)) (rel lt 1 0)) (.head _) ?_
  refine .unpack (.eq 0 (j+2)) (rel lt 1 0) (.tail _ (.head _)) ?_
  refine .cut (rel lt (i+2) 0) (by rw [size]; omega) ?_ ?_
  · refine .replace 0 (j+2) (rel lt (i+3) 0) (by rw [size]; omega) (.tail _ (.head _)) ?_ ?_
    · cases lt <;> exact .head _
    · cases lt <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · refine .replace 1 (i+2) (rel lt 0 1) (by rw [size]; omega)
      (.tail _ (.tail _ (.tail _ (.head _)))) ?_ ?_
    · cases lt <;> exact .tail _ (.tail _ (.head _))
    · cases lt <;> exact .head _

def comparison (lt : Bool) (i j : Nat) : Signed.Formula :=
  .atom (if lt then .lt (.var i) (.var j) else .eq (.var i) (.var j))

def check (lt : Bool) (hi : i < xs.length) (hj : j < xs.length)
    (c : Checks xs (NumberTerms.formula xs (comparison lt i j)) (atomCode (rel lt i j))) :
    SignedCheck xs (comparison lt i j) := by
  have r := transfer (by rw [size]; omega) (forward lt (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    (backward lt (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)) c
  cases lt <;> exact r

end Relation

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
