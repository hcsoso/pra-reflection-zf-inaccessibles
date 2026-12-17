import TimeTravelZF.CounterGuardNegative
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


def negative (ok : u.arity ≤ xs.length) (c : MatrixCheck (NumberTerms.under xs) δ) :
    Given xs (resultAt (NumberTerms.expr xs u)) [syntaxAt xs.length (bounded u δ)]
      (NumberTerms.formula xs (bounded u δ)).neg := by
  let r := evaluateTerm xs u ok
  refine Given.useFact (Atom.fitsFail r.width (by simp only [output,Pattern.width]; omega)) r.sound ?_
  let f := Reject.openCandidate u (NumberTerms.expr xs u) c
  refine ⟨f.program,f.cost,?_⟩
  intro Δ d g b env s h
  rw [bounded,NumberTerms.formula,asGuard] at h
  exact f.run b env s (.impIntro (.impElim (PRA.under _ h)
    (Search.toExistence c.decision (.logical (.premise .zero)))))

def check (ok : (body u δ).arity ≤ xs.length+1) (c : MatrixCheck (NumberTerms.under xs) δ)
    (yes : MatrixCheck (selected u c :: xs) (body u δ)) : MatrixCheck xs (bounded u δ) := by
  have hu : u.arity ≤ xs.length := by rw [width] at ok; omega
  let good := positive ok c yes
  let bad := negative hu c
  refine ⟨?_,good.program,good.cost,bad.program,bad.cost,?_,?_⟩
  · rw [bounded,NumberTerms.formula,asGuard]
    exact Search.decision _ c.decision
  · intro Δ d g b env h mem
    refine good.run b env.rich (.cons ?_ .nil) h
    rw [Pattern.code,codeAt]
    exact mem
  · intro Δ d g b env h mem
    refine bad.run b env.rich (.cons ?_ .nil) h
    rw [codeAt]
    exact mem

/-- A bound is an arbitrary polynomial in the earlier variables.
Universal bounds are expressed by negating a bounded existential. -/
inductive Matrix : Signed.Formula → Type
  | atom (a : Signed.Atom) : Matrix (.atom a)
  | neg {δ : Signed.Formula} : Matrix δ → Matrix δ.neg
  | conj {δ ε : Signed.Formula} : Matrix δ → Matrix ε → Matrix (.conj δ ε)
  | existsBelow (u : Signed.Term) {δ : Signed.Formula} : Matrix δ → Matrix (bounded u δ)

def compile {n : Nat} {δ : Signed.Formula} (xs : List (Term n)) (h : Matrix δ)
    (ok : δ.arity ≤ xs.length) : MatrixCheck xs δ := by
  match h with
  | .atom a => exact polynomialAtom xs a ok
  | .neg a => exact Checks.neg (compile xs a ok)
  | .conj a b =>
    exact Checks.conj (compile xs a (Nat.max_le.mp ok).1) (compile xs b (Nat.max_le.mp ok).2)
  | @Matrix.existsBelow u δ h =>
    have fit : (body u δ).arity ≤ xs.length+1 := by
      change (body u δ).arity - 1 ≤ xs.length at ok
      omega
    have bounds := Nat.max_le.mp (show max (guard u).arity δ.arity ≤ xs.length+1 from fit)
    let c := compile (NumberTerms.under xs) h (by
      simp only [NumberTerms.under,List.length_cons,List.length_map]; exact bounds.2)
    let ys := selected u c :: xs
    exact check fit c (Checks.conj (polynomialAtom ys (.lt (.var 0) (shiftTerm u)) bounds.1)
      (compile ys h bounds.2))
termination_by structural h

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal


namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Evaluation

/-- A universal number quantifier with arbitrary bounded matrix and
number parameters, using only primitive recursive stopping. -/
noncomputable def reflectBounded {k : Nat} {δ : Signed.Formula} (h : Graph.Bounded.Matrix δ)
    (ok : (universal δ).arity ≤ k) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) := by
  refine reflectTest ok (Graph.Bounded.compile _ h ?_)
  rw [inputCount]
  simp only [universal,Signed.Formula.arity] at ok
  omega

end TimeTravelZF.ZFReduction
