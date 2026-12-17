import TimeTravelZF.CounterProductStep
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
namespace Binary
open Graph.Trace
open Numerals (moveContext moveScript)
open Conflict (subSlots subPattern subScript subCost litSlots)
variable {mul up : Bool} {m : Nat} {i j h : Term n}

namespace ProductRun
open Code (labels subLabels)

theorem subInner (up : Bool) (σ : Fin m → Term n) (x i : Term m) :
    (inner up x i).subst σ = inner up (x.subst σ) (i.subst σ) := by
  cases up <;> simp only [inner,Bool.false_eq_true,↓reduceIte,Counter.join,Counter.args,
    TreeScan.push,Term.subst_binary,Numerals.substLit,ProductWitness.subProgram,
    ProductWitness.subTarget,forward,down,subScript] <;> rw [litSlots σ,subLabels]

theorem subInnerCost (up : Bool) (σ : Fin m → Term n) (x i : Term m) :
    (innerCost up x i).subst σ = innerCost up (x.subst σ) (i.subst σ) := by
  cases up <;> simp only [innerCost,Bool.false_eq_true,↓reduceIte,
    Term.subst_binary,Term.subst_unary,ProductWitness.subLength,forward,down,subCost] <;>
    rw [litSlots σ,subLabels]

theorem subGrow (up : Bool) (σ : Fin m → Term n) (x i q : Term m) :
    (grow up x i q).subst σ = grow up (x.subst σ) (i.subst σ) (q.subst σ) := by
  simp only [grow,branch,Scheme.script,Strict.recursor,Counter.join,Counter.args,forceCode,
    TreeScan.push,negCode,Term.subst_binary,Term.subst_unary,Term.subst_one,Numerals.substLit,
    Code.subCounter,subInner]

theorem subLonger (up : Bool) (σ : Fin m → Term n) (x i t : Term m) :
    (longer up x i t).subst σ = longer up (x.subst σ) (i.subst σ) (t.subst σ) := by
  simp only [longer,branchCost,Scheme.total,Strict.recursor,Term.subst_binary,Term.subst_unary,
    subInnerCost]

def scheme (up : Bool) : Scheme true up where
  seed x := (first up x).program
  cost x := (first up x).cost
  grow := grow up
  longer := longer up
  subSeed σ x := by
    unfold first
    rw [subScript,litSlots,subLabels,Term.subst_zero]
  subStart σ x := by
    unfold first
    rw [subCost,litSlots,subLabels,Term.subst_zero]
  subGrow := subGrow up
  subLonger := subLonger up
  baseRun := baseRun up
  growRun := growRun up

end ProductRun

def arithmetic : (mul up : Bool) → Scheme mul up
  | false, up => SumRun.scheme up
  | true, up => ProductRun.scheme up

/-- Uniform script correctness in PRA, for arbitrary arithmetic
inputs and either direction of either binary graph. -/
def refute (mul up : Bool) (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (Code.claim mul up x y))) :
    Proof Δ (segment ((arithmetic mul up).script x y) d g b ((arithmetic mul up).total x y)) :=
  (arithmetic mul up).refute b sc h

end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
