import TimeTravelZF.CounterRich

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

namespace Task
open Numerals

def preserve (s : Supply Δ ρ Term.numeral g Γ) (x y : Term n) :
    Supply Δ ρ Term.numeral (inside x y g) (Γ.map Pattern.lift) := by
  have moved := s.move
  rw [Rename.extendNumerals] at moved
  exact ((moved.keep _).keep _).keep _

def chooseCode (j : Nat) (p q : Term n) :=
  Numerals.prepare j (Counter.join (existsNum p (.numeral j))
    (openCode (memAt (.numeral j)) (num p) q) (script p (.numeral j)))

def chooseCost (p t : Term n) :=
  Term.unary .succ (.unary .succ (.unary .succ
    (.binary .add (.unary .succ (.unary .succ t)) (total p))))

def chooseRun (p b : Term n) (env : Rich Δ xs d g) (s : Supply Δ ρ Term.numeral g Γ)
    (sub : ∀ {g' b' : Term n}, Rich Δ (p :: xs) (.unary .succ d) g' →
      Supply Δ ρ Term.numeral g' (.mem 0 (xs.length+1) :: Γ.map Pattern.lift) →
      Proof Δ (segment q (.unary .succ d) g' b' t)) :
    Proof Δ (segment (chooseCode xs.length p q) d g b (chooseCost p t)) := by
    refine extract env.scope env.omegaHere ?_
    intro sc
    let j := xs.length
    have z : Proof Δ (present (Numerals.prepared j g) (Numerals.start (.numeral j))) := presentHead _ _
    have step : Proof Δ (present (Numerals.prepared j g) (Numerals.law (.numeral j))) :=
      presentTail _ (presentHead _ _)
    have fit := available p sc z
    have right := refuteDenial (p := p) b (scopeCons (negateFit fit) sc)
      (presentTail _ z) (presentTail _ step) (presentHead _ _)
    refine cut fit ?_ right
    have more := (env.prepare sc).add fit
    refine openBlock (x := memAt (.numeral j)) (y := num p) more.scope (presentHead _ _) ?_
    have fresh := more.insert (x := memAt (.numeral j)) (y := num p) (p := p)
      (presentHead _ _) (presentTail _ (presentHead _ _))
    refine sub fresh (.cons (presentHead _ _) ?_)
    exact preserve (((((s.keep _).keep _).keep _).keep _).keep _) _ _

/-- Open the required numeral on the left of a cut. Its existence
is checked by the earlier induction on the right. -/
def choose (p : Term n)
    (t : Task (p :: xs) ρ (.mem 0 (xs.length+1) :: Γ.map Pattern.lift)) :
    Task xs ρ Γ where
  program := chooseCode xs.length p t.program
  cost := chooseCost p t.cost
  run b env s := chooseRun p b env s (fun fresh hyps => t.run _ fresh hyps)

def bind (p : Term n) (t : Task (p :: xs) ρ (Γ.map Pattern.lift)) : Task xs ρ Γ :=
  choose p (t.weaken (fun _ h => .tail _ h))

def shifts : Nat → List Pattern → List Pattern
  | 0, Γ => Γ
  | k+1, Γ => shifts k (Γ.map Pattern.lift)

def bindAll : (ps : List (Term n)) → {xs : List (Term n)} → {Γ : List Pattern} →
    Task (ps.reverse ++ xs) ρ (shifts ps.length Γ) → Task xs ρ Γ
  | [], _, _, t => t
  | p :: ps, xs, Γ, t => by
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at t
    exact bind p (bindAll ps t)

end Task

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
