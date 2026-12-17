import TimeTravelZF.CounterCycle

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

/-- One direction of a test, with its own exact running time. -/
structure Branch (xs : List (Term n)) (P : Formula n) (x : Term n) where
  program : Term n
  cost : Term n
  run : ∀ {Δ : List (Formula n)} {d g : Term n}, (b : Term n) → Environment Δ xs d g →
    Proof Δ P → Proof Δ (present g x) → Proof Δ (segment program d g b cost)

namespace Branch
variable {A B : Pattern} {u v : Nat} {R : Formula n}

def exclude (fit : A.width ≤ xs.length+1) (bad : Derives (xs.length+1) [A,B])
    (c : Branch xs P (negCode (atomCode A))) : Branch xs P (atomCode B) :=
  let f := bad.compile (n := n) Term.numeral Term.numeral
  { program := Counter.join (atomCode A) f.program c.program
    cost := .unary .succ (.binary .add f.cost c.cost)
    run := fun b env h mem => by
      have ok := Pattern.scope Term.numeral A fit env.cover
      exact cut ok
        (f.run _ env.cover (env.add ok).scope (.cons (presentHead _ _) (.cons (presentTail _ mem) .nil)))
        (c.run b (env.add (negateFit ok)) h (presentHead _ _)) }

def choose (p : Decision P) (yes : Branch xs P x) (no : Branch xs Q x)
    (other : ∀ {Δ : List (Formula n)}, Proof Δ R → Proof Δ P.neg → Proof Δ Q) :
    Branch xs R x where
  program := p.choose yes.program no.program
  cost := p.choose yes.cost no.cost
  run := fun {Δ} {_ _} b env h mem => by
    refine Orient.split P ?_ ?_
    · have a : Proof (P :: Δ) P := .logical (.premise .zero)
      have sub := yes.run b (env.under P) a (PRA.under _ mem)
      exact Numerals.moveScript (p.yes a _ _).symmEq (moveLength (p.yes a _ _).symmEq sub)
    · have a : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
      have sub := no.run b (env.under P.neg) (other (PRA.under _ h) a) (PRA.under _ mem)
      exact Numerals.moveScript (p.no a _ _).symmEq (moveLength (p.no a _ _).symmEq sub)

def eqYes (hu : u < xs.length) (hv : v < xs.length) :
    Branch xs (.eq (xs.getD u .zero) (xs.getD v .zero)) (negCode (atomCode (.eq u v))) where
  program := Conflict.proveEq (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) (xs.getD u .zero)
  cost := Conflict.eqCost (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) (xs.getD u .zero)
  run b env h mem := Conflict.equalRun (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) b env.cover env.scope
    (Conflict.read env hu) (Conflict.read env hv) h mem

def smaller (x y : Term n) := nonzeroTerm (.binary .sub y x)

def ltYes (hu : u < xs.length) (hv : v < xs.length) :
    Branch xs (smaller (xs.getD u .zero) (xs.getD v .zero)) (negCode (atomCode (.mem u v))) where
  program := Strict.proveMem (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv)
    (xs.getD u .zero) (xs.getD v .zero)
  cost := Strict.memCost (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv)
    (xs.getD u .zero) (xs.getD v .zero)
  run b env h mem := Strict.memberRun (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) b env.cover env.scope
    (Conflict.read env hu) (Conflict.read env hv) h mem

def reverse (ne : Proof Δ (Formula.eq x y).neg) (ge : Proof Δ (smaller x y).neg) :
    Proof Δ (smaller y x) := by
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) ?_ ?_
  · have h : Proof (Internal.lower x y :: Δ) (Internal.lower x y) := assumeEq
    refine .impIntro (.impElim (PRA.under _ (PRA.under _ ne)) ?_)
    exact (PRA.under _ h.symmEq).eqTrans
      ((mapTwo .add (.refl _) assumeEq).eqTrans (addZero _))
  · exact .absurd (.impElim (PRA.under _ ge) (diffLive (PairRange.strictBound assumeEq)))

def decideLt (x y : Term n) : Decision (smaller x y) :=
  (Decision.equality (.binary .sub y x) .zero).neg

def eqNo (hu : u < xs.length) (hv : v < xs.length) :
    Branch xs (Formula.eq (xs.getD u .zero) (xs.getD v .zero)).neg (atomCode (.eq u v)) :=
  choose (decideLt _ _)
    (exclude (by simp only [Pattern.width]; omega)
      (Strict.Cycle.forward (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv)) (ltYes hu hv))
    (exclude (by simp only [Pattern.width]; omega)
      (Strict.Cycle.reverse (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv)) (ltYes hv hu))
    reverse

def ltNo (hu : u < xs.length) (hv : v < xs.length) :
    Branch xs (smaller (xs.getD u .zero) (xs.getD v .zero)).neg (atomCode (.mem u v)) :=
  choose (Decision.equality _ _)
    (exclude (by simp only [Pattern.width]; omega)
      (Extension.weaken (Strict.Cycle.forward (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv))
        (Ω := [.eq u v,.mem u v]) (by simp [List.cons_subset])) (eqYes hu hv))
    (exclude (by simp only [Pattern.width]; omega)
      (Strict.Cycle.loop (Nat.lt_succ_of_lt hv) (Nat.lt_succ_of_lt hu)) (ltYes hv hu))
    (fun ge ne => reverse ne ge)

def check (p : Decision P) (yes : Branch xs P (negCode x)) (no : Branch xs P.neg x) :
    Checks xs P x := ⟨p,yes.program,yes.cost,no.program,no.cost,yes.run,no.run⟩

def equal (hu : u < xs.length) (hv : v < xs.length) :
    SignedCheck xs (.atom (.eq (.var u) (.var v))) :=
  Relation.check false hu hv (check (Decision.equality _ _) (eqYes hu hv) (eqNo hu hv))

def less (hu : u < xs.length) (hv : v < xs.length) :
    SignedCheck xs (.atom (.lt (.var u) (.var v))) :=
  Relation.check true hu hv (check (decideLt _ _) (ltYes hu hv) (ltNo hu hv))

end Branch

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
