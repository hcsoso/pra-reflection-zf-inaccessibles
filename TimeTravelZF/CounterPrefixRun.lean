import TimeTravelZF.CounterGuardCompile
set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

namespace Prefix
variable {n k r : Nat} {δ A : Signed.Formula} {Δ : List (Formula n)}
variable {xs ws : List (Term n)} {d g p b w : Term n} {P : Formula n}

/-- The list of witnesses below is in opening order. The most
recently opened numeral occupies the first arithmetic slot. -/
def all : Nat → Signed.Formula → Signed.Formula
  | 0, A => A
  | r+1, A => universal (all r A)

theorem allArity (r : Nat) (δ : Signed.Formula) :
    (all r δ).arity = δ.arity - r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [all,universal,Signed.Formula.arity,ih]; omega

def insert (w : Term n) (A : Signed.Formula) (env : Rich Δ xs d g)
    (sc : Proof Δ (inScope (.unary .succ d) (proofContext xs.length A w g))) :
    Rich Δ (w :: xs) (.unary .succ d) (proofContext xs.length A w g) where
  scope := sc
  cover := by
    have more := env.cover.more
    rw [Rename.extendNumerals] at more
    exact more
  values := by
    have old : Values Δ (prepared xs.length g) xs :=
      addHead _ (addHead _ (addHead _ (addHead _ env.values)))
    have next : Values Δ (introContext xs.length w (prepared xs.length g)) (w :: xs) :=
      introduce (addHead _ old) (presentTail _ (presentHead _ _))
    exact addHead _ (addHead _ (addHead _ next))
  omegaHere := by
    have old : Proof Δ (present (prepared xs.length g) (omegaAt xs.length)) :=
      presentTail _ (presentTail _ (presentTail _ (presentTail _ env.omegaHere)))
    exact presentTail _ (presentTail _ (presentTail _
      (keepInside _ _ (presentTail _ old) (offsetLift _))))

structure Run (xs : List (Term n)) (A : Signed.Formula) (P : Formula n) where
  code : Term n
  cost : Term n
  run : ∀ {Δ : List (Formula n)} {d g : Term n} (b : Term n),
    Rich Δ xs d g → Proof Δ (present g (matrixCode xs.length A)) →
    Proof Δ P → Proof Δ (segment code d g b cost)

def wrap (ok : (universal A).arity ≤ xs.length) (sub : Run (w :: xs) A P) :
    Run xs (universal A) P where
  code := combined xs.length A w sub.code
  cost := combinedLength w sub.cost
  run b env mem h := atCounterexample (b := b) ok env.scope env.omegaHere mem
    (fun sc => sub.run _ (insert w A env sc) (presentHead _ _) h)

def build (h : Graph.Bounded.Matrix δ) (xs : List (Term n)) :
    (ws : List (Term n)) → (all ws.length δ).arity ≤ xs.length →
    Run xs (all ws.length δ) (NumberTerms.formula (ws.reverse ++ xs) δ).neg
  | [], ok =>
    let c := Graph.Bounded.compile xs h ok
    ⟨c.noCode,c.noCost,fun b env mem fail => c.negative b env.checking fail mem⟩
  | w :: ws, ok => by
    have fit : (all ws.length δ).arity ≤ (w :: xs).length := by
      rw [allArity,List.length_cons] at ok
      rw [allArity,List.length_cons]
      omega
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact wrap ok (build h (w :: xs) ws fit)
termination_by ws => ws.length

end Prefix
end TimeTravelZF.ZFReduction
