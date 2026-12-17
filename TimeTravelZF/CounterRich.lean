import TimeTravelZF.CounterOrder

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

/-- The extra slot after the numeric inputs denotes the least inductive set. -/
structure Rich (Δ : List (Formula n)) (xs : List (Term n)) (d g : Term n)
    extends Environment Δ xs d g where
  omegaHere : Proof Δ (present g (Numerals.omegaAt xs.length))

namespace Rich

def add (env : Rich Δ xs d g) (e : Proof Δ (fitsAt d x)) :
    Rich Δ xs d (TreeScan.push x g) where
  toEnvironment := env.toEnvironment.add e
  omegaHere := presentTail _ env.omegaHere

def under (env : Rich Δ xs d g) (P : Formula n) : Rich (P :: Δ) xs d g where
  toEnvironment := env.toEnvironment.under P
  omegaHere := PRA.under _ env.omegaHere

def insert (env : Rich Δ xs d g) (m : Proof Δ (present g (block x y)))
    (value : Proof Δ (present (inside x y g) (Numerals.num p))) :
    Rich Δ (p :: xs) (.unary .succ d) (inside x y g) where
  scope := insideScope env.scope m
  values := Numerals.introduce env.values value
  cover := by
    have h := env.cover.more
    rw [Rename.extendNumerals] at h
    exact h
  omegaHere := keepInside _ _ env.omegaHere (Numerals.offsetLift _)

def prepare (env : Rich Δ xs d g) (sc : Proof Δ (inScope d (Numerals.prepared xs.length g))) :
    Rich Δ xs d (Numerals.prepared xs.length g) where
  scope := sc
  values := Numerals.addHead _ (Numerals.addHead _ (Numerals.addHead _ (Numerals.addHead _ env.values)))
  cover := env.cover
  omegaHere := presentTail _ (presentTail _ (presentTail _ (presentTail _ env.omegaHere)))

end Rich

/-- A script may use the numeral at each input, the least inductive set
and a specified list of hypotheses. Its length does not depend on the
surrounding ZF proof stack. -/
structure Task (xs : List (Term n)) (ρ : Rename.Slots n) (Γ : List Pattern) where
  program : Term n
  cost : Term n
  run : ∀ {Δ : List (Formula n)} {d g : Term n}, (b : Term n) → Rich Δ xs d g →
    Supply Δ ρ Term.numeral g Γ → Proof Δ (segment program d g b cost)

namespace Task

def fixed (h : Derives (xs.length+1) Γ) : Task xs ρ Γ :=
  let r := h.compile ρ Term.numeral
  ⟨r.program,r.cost,fun b env supply => r.run b env.cover env.scope supply⟩

def restrict (s : Supply Δ ρ Term.numeral g Γ) :
    (Ω : List Pattern) → Ω ⊆ Γ → Supply Δ ρ Term.numeral g Ω
  | [], _ => .nil
  | _ :: Ω, h => .cons (s.get (h (.head _))) (restrict s Ω (fun _ e => h (.tail _ e)))

def weaken (t : Task xs ρ Γ) (h : Γ ⊆ Ω) : Task xs ρ Ω :=
  ⟨t.program,t.cost,fun b env s => t.run b env (restrict s _ h)⟩

def cutAt (fit : A.width ≤ xs.length+1) (left : Task xs ρ (A :: Γ))
    (right : Task xs ρ (A.neg :: Γ)) : Task xs ρ Γ where
  program := Counter.join (Pattern.code ρ Term.numeral A) left.program right.program
  cost := .unary .succ (.binary .add left.cost right.cost)
  run b env s := by
    have ok := Pattern.scope ρ A fit env.cover
    exact cut ok (left.run _ (env.add ok) (s.add A))
      (right.run b (env.add (negateFit ok)) (s.add A.neg))

def fromInput {i j : Nat} (e : xs[j]? = some (ρ i))
    (t : Task xs ρ (.value i j :: Γ)) : Task xs ρ Γ :=
  ⟨t.program,t.cost,fun b env s => t.run b env (.cons (env.values j (ρ i) e) s)⟩

end Task

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal

namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

def richInstance {k : Nat} {δ : Signed.Formula} (h : Instance k δ) :
    Rich (assumptions k δ) (inputs k) (.unary .succ (matrixFocus k δ).depth) (actual k δ) where
  toEnvironment := instanceEnv h
  omegaHere := by
    rw [inputCount]
    have old : Proof (assumptions k δ) (present (prepared k (matrixFocus k δ).context) (omegaAt k)) :=
      presentTail _ (presentTail _ (presentTail _ (presentTail _ (matrixOmega k δ))))
    exact presentTail _ (presentTail _ (presentTail _
      (keepInside _ _ (presentTail _ old) (offsetLift _))))

end TimeTravelZF.ZFReduction
