import TimeTravelZF.CounterGiven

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
variable {B : Pattern} {m i j : Nat}

namespace Atom
variable {U V : Pattern}

def left := Pattern.value 0 0
def right := Pattern.value 1 0
def numeric (lt : Bool) := pair left right (Relation.rel lt 1 0)

def byWitness (lt : Bool) :
    Derives (m+2) [Relation.rel lt 1 0,.value 0 1,.value 1 0,(twice (numeric lt)).neg] := by
  refine instantiate (body left right (Relation.rel lt 1 0)) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine .split (.value 0 1) ((Pattern.value 1 0).conj (Relation.rel lt 1 0)) (.head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · refine .split (.value 1 0) (Relation.rel lt 1 0) (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)

def test (lt : Bool) (x y : Term n) : Formula n :=
  if lt then Branch.smaller x y else .eq x y

def directYes (lt : Bool) (x y : Term n) (xs : List (Term n)) :
    Branch (y :: x :: xs) (test lt x y) (negCode (atomCode (Relation.rel lt 1 0))) := by
  cases lt
  · exact Branch.eqYes (u := 1) (v := 0) (by simp) (by simp)
  · exact Branch.ltYes (u := 1) (v := 0) (by simp) (by simp)

def yes (lt : Bool) (x y : Term n) (xs : List (Term n)) :
    Given xs (Strict.slots x y) [(numeric lt).neg] (test lt x y) := by
  refine Given.bind x (Given.bind y ?_)
  refine Given.supplyValue (i := 1) (j := 0) rfl ?_
  refine Given.supplyValue (i := 0) (j := 1) rfl ?_
  refine Given.cutAt (A := Relation.rel lt 1 0)
    (by rw [Relation.size]; simp) (Given.pureTask (Task.fixed (byWitness lt))) ?_
  let r := directYes lt x y xs
  refine ⟨r.program,r.cost,?_⟩
  intro Δ d g b env s h
  have e : Pattern.code (Strict.slots x y) Term.numeral (Relation.rel lt 1 0).neg =
      negCode (atomCode (Relation.rel lt 1 0)) := by cases lt <;> rfl
  exact r.run b env.toEnvironment h (e ▸ s.get (.head _))

def directNo (lt : Bool) (x y : Term n) :
    Branch [y,x] (test lt x y).neg (atomCode (Relation.rel lt 1 0)) := by
  cases lt
  · exact Branch.eqNo (u := 1) (v := 0) (by simp) (by simp)
  · exact Branch.ltNo (u := 1) (v := 0) (by simp) (by simp)

def openTwo (a b r q : Term n) :=
  let h := sourceJoin b r
  TreeScan.push (.numeral 7) (.binary .pairCode (block a h)
    (openCode a h (Numerals.unpackCode b r q)))

def freshPair (a b r g : Term n) :=
  Numerals.addBoth b r (inside a (sourceJoin b r) (TreeScan.push (block a (sourceJoin b r)) (lifted g)))

def afterTwo (h : Proof Δ (inScope d g))
    (mem : Proof Δ (present g (existsCode (block a (sourceJoin x y)))))
    (sub : Proof Δ (inScope (.unary .succ (.unary .succ d)) (freshPair a x y g)) →
      Proof Δ (segment q (.unary .succ (.unary .succ d)) (freshPair a x y g) b t)) :
    Proof Δ (segment (openTwo a x y q) d g b (Numerals.four t)) := by
  have sc := scopeCons (existsScope (memberScope h mem)) (liftScope h)
  have sc' := insideScope (x := a) (y := sourceJoin x y) sc (presentHead _ _)
  have here : Proof Δ (present (inside a (sourceJoin x y)
      (TreeScan.push (block a (sourceJoin x y)) (lifted g))) (sourceJoin x y)) :=
    presentTail a (presentHead _ _)
  exact witness h mem (openBlock sc (presentHead _ _)
    (unpack sc' here (sub (Numerals.bothScope sc' here))))

def no (lt : Bool) (x y : Term n) (xs : List (Term n)) :
    Given xs (Strict.slots x y) [numeric lt] (test lt x y).neg := by
  let r := directNo lt x y
  let a := Numerals.result x (.numeral 1)
  let c := Numerals.result y .zero
  let z := atomCode (n := n) (Relation.rel lt 1 0)
  refine ⟨openTwo a c z r.program,Numerals.four r.cost,?_⟩
  intro Δ d g b env s h
  have mem : Proof Δ (present g (existsCode (block a (sourceJoin c z)))) := by
    have k := s.get (A := numeric lt) (.head _)
    cases lt <;> exact k
  refine afterTwo env.scope mem ?_
  intro sc
  refine r.run b ⟨sc,?_,?_,by intro e; contradiction⟩ h (presentTail _ (presentHead _ _))
  · intro j i e
    match j with
    | 0 =>
      have eq : y = i := Option.some.inj e
      subst i
      exact presentHead _ _
    | 1 =>
      have eq : x = i := Option.some.inj e
      subst i
      exact presentTail _ (presentTail _ (presentHead _ _))
    | j+2 => simp at e
  · have more := env.cover.more.more
    rw [Rename.extendNumerals,Rename.extendNumerals] at more
    exact fun j hj => more j (by simp at hj; omega)

end Atom
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
