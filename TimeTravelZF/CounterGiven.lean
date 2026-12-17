import TimeTravelZF.CounterMonotone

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

/-- The arithmetic premise controls the proof, but is never inserted
as a formula in the set-theoretic context. -/
structure Given (xs : List (Term n)) (ρ : Rename.Slots n) (Γ : List Pattern) (P : Formula n) where
  program : Term n
  cost : Term n
  run : ∀ {Δ : List (Formula n)} {d g : Term n}, (b : Term n) → Rich Δ xs d g →
    Supply Δ ρ Term.numeral g Γ → Proof Δ P → Proof Δ (segment program d g b cost)

namespace Given

def pureTask (r : Task xs ρ Γ) : Given xs ρ Γ P :=
  ⟨r.program,r.cost,fun b env s _ => r.run b env s⟩

def weaken (t : Given xs ρ Γ P) (h : Γ ⊆ Ω) : Given xs ρ Ω P :=
  ⟨t.program,t.cost,fun b env s => t.run b env (Task.restrict s _ h)⟩

def bind (p : Term n) (r : Given (p :: xs) ρ (Γ.map Pattern.lift) P) :
    Given xs ρ Γ P where
  program := Task.chooseCode xs.length p r.program
  cost := Task.chooseCost p r.cost
  run b env s h := Task.chooseRun p b env s (fun fresh supply =>
    r.run _ fresh (Task.restrict supply _ (fun _ e => .tail _ e)) h)

def cutAt (fit : A.width ≤ xs.length+1) (left : Given xs ρ (A :: Γ) P)
    (right : Given xs ρ (A.neg :: Γ) P) : Given xs ρ Γ P where
  program := Counter.join (Pattern.code ρ Term.numeral A) left.program right.program
  cost := .unary .succ (.binary .add left.cost right.cost)
  run b env s h := by
    have ok := Pattern.scope ρ A fit env.cover
    exact cut ok (left.run _ (env.add ok) (s.add A) h)
      (right.run b (env.add (negateFit ok)) (s.add A.neg) h)

def useFact (fit : A.width ≤ xs.length+1) (proof : Task xs ρ [A])
    (r : Given xs ρ (A.neg :: Γ) P) : Given xs ρ Γ P :=
  cutAt fit (pureTask (proof.weaken (by simp [List.cons_subset]))) r

def supplyValue {i j : Nat} (e : xs[j]? = some (ρ i))
    (r : Given xs ρ (.value i j :: Γ) P) : Given xs ρ Γ P :=
  ⟨r.program,r.cost,fun b env s h => r.run b env (.cons (env.values j (ρ i) e) s) h⟩

end Given

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
