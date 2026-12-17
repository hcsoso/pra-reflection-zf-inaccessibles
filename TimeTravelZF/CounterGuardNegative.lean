import TimeTravelZF.CounterGuardPositive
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

variable {u : Signed.Term} {δ : Signed.Formula} {k : Nat}

namespace Reject

def reader (k : Nat) (u : Signed.Term) (p : Term n) :=
  (readGuard (m := k+1) (value u)).compile (resultAt p) Term.numeral

def combine (u : Signed.Term) (p : Term n) (c : MatrixCheck (NumberTerms.under xs) δ) :=
  Counter.join (below p) (script c.noCode Term.var p) (reader xs.length u p).program

def cost (u : Signed.Term) (p : Term n) (c : MatrixCheck (NumberTerms.under xs) δ) :=
  Term.unary .succ (.binary .add (total c.noCost Term.var p) (reader xs.length u p).cost)

/-- Cutting on membership in the bound separates the arithmetic scan
from the fixed deduction reading the translated comparison. -/
def run (c : MatrixCheck (NumberTerms.under xs) δ) (b : Term n)
    (sc : Proof Δ (inScope d g)) (cov : Clauses.Covers Δ d (xs.length+2) Term.numeral)
    (om : Proof Δ (present g (Numerals.omegaAt (xs.length+1))))
    (params : Parameters.Listed g 1 xs Δ)
    (mat : Proof Δ (present g (matrixCode (xs.length+1) δ)))
    (cmp : Proof Δ (present g (matrixCode (xs.length+1) (guard u))))
    (rule : Proof Δ (present g (Pattern.code (resultAt p) Term.numeral
      (failure (value u) output).neg.lift)))
    (fail : Proof Δ (Search.found c.decision.test Term.var p).neg) :
    Proof Δ (segment (combine u p c) d g b (cost u p c)) := by
  have fit : Proof Δ (fitsAt d (below p)) :=
    Pattern.scope (slots p) (belowAt 0) (m := xs.length+2)
      (Nat.le_trans (by decide : (belowAt 0).width ≤ 1) (by omega)) cov
  refine cut fit (Parameters.run c _ (scopeCons fit sc) cov (presentTail _ om)
    (fun j i e => presentTail _ (params j i e)) (presentTail _ mat) (presentHead _ _) fail) ?_
  rw [← guardCode p] at cmp
  exact (reader xs.length u p).run b cov (scopeCons (negateFit fit) sc)
    (.cons (presentHead _ _) (.cons (presentTail _ cmp) (.cons (presentTail _ rule) .nil)))

def program (u : Signed.Term) (p : Term n) (c : MatrixCheck (NumberTerms.under xs) δ) :=
  let k := xs.length+1
  let a := matrixCode (n := n) k (guard u)
  let r := matrixCode (n := n) k δ
  openCode (Numerals.memAt (.numeral xs.length)) (sourceJoin a r)
    (Numerals.unpackCode a r (combine u p c))

def length (u : Signed.Term) (p : Term n) (c : MatrixCheck (NumberTerms.under xs) δ) :=
  Term.unary .succ (.unary .succ (.unary .succ (cost u p c)))

theorem shape (p : Term n) (k : Nat) (u : Signed.Term) (δ : Signed.Formula) :
    Pattern.code (resultAt p) Term.numeral (syntaxAt k (bounded u δ)) =
      block (Numerals.memAt (.numeral k)) (sourceJoin (matrixCode (k+1) (guard u))
        (matrixCode (k+1) δ)) := by
  change Pattern.code (resultAt p) Term.numeral
    ((Pattern.mem 0 (k+1)).conj ((syntaxAt (k+1) (guard u)).conj (syntaxAt (k+1) δ))).ex = _
  rw [Pattern.code,Rename.extendNumerals,Pattern.code,Pattern.code,Pattern.code,codeAt,codeAt]
  rfl

def openCandidate (u : Signed.Term) (p : Term n) (c : MatrixCheck (NumberTerms.under xs) δ) :
    Given xs (resultAt p) [(failure (value u) output).neg,syntaxAt xs.length (bounded u δ)]
      (Search.found c.decision.test Term.var p).neg := by
  refine ⟨program u p c,length u p c,?_⟩
  intro Δ d g b env s fail
  have h := s.get (.tail _ (.head _))
  rw [shape] at h
  let a := matrixCode (n := n) (xs.length+1) (guard u)
  let r := matrixCode (n := n) (xs.length+1) δ
  let w := Numerals.memAt (n := n) (.numeral xs.length)
  have sc := insideScope env.scope h
  have pair : Proof Δ (present (inside w (sourceJoin a r) g) (sourceJoin a r)) :=
    presentTail _ (presentHead _ _)
  have cov := env.cover.more
  rw [Rename.extendNumerals] at cov
  have rule := (Task.preserve s w (sourceJoin a r)).get (.head _)
  refine openBlock env.scope h (unpack sc pair (run (u := u) (p := p) c b
    (Numerals.bothScope sc pair) cov ?_ ?_ (presentTail _ (presentHead _ _))
    (presentHead _ _) (presentTail _ (presentTail _ rule)) fail))
  · exact presentTail _ (presentTail _ (keepInside _ _ env.omegaHere (Numerals.offsetLift _)))
  · intro j i e
    rw [Nat.add_comm 1 j]
    exact presentTail _ (presentTail _
      (keepInside _ _ (env.values j i e) (Numerals.shiftResult _ _)))

end Reject
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
