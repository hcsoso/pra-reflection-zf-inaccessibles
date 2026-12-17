import TimeTravelZF.CounterConflictRun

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

namespace Conflict
open Template Numerals Rename
variable {m k : Nat} {Γ : List Pattern}

def subSlots (σ : Fin m → Term n) (v : Rename.Slots m) : Rename.Slots n := fun j => (v j).subst σ

theorem upSlots (σ : Fin m → Term n) (v : Rename.Slots m) :
    subSlots σ (Rename.extend v) = Rename.extend (subSlots σ v) := substExt _ _

theorem litSlots (σ : Fin m → Term n) :
    subSlots σ Term.numeral = Term.numeral := funext (substLit σ)

theorem subResult (σ : Fin m → Term n) (i x : Term m) :
    (result i x).subst σ = result (i.subst σ) (x.subst σ) := by
  simp only [Numerals.result,block,num,sourceJoin,existsCode,joinCode,tagTerm,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,substShape,substExt,substLit,Numerals.slots]
  rfl

theorem subPattern (σ : Fin m → Term n) (ρ v : Rename.Slots m) (A : Pattern) :
    (Pattern.code ρ v A).subst σ = Pattern.code (subSlots σ ρ) (subSlots σ v) A := by
  induction A generalizing v <;>
    simp only [Pattern.code,joinCode,tagTerm,negCode,sourceJoin,existsCode,
      Term.subst_binary,Term.subst_unary,Term.subst_one,substLit,subResult, *,upSlots] <;> rfl

theorem subScript (σ : Fin m → Term n) (ρ v : Rename.Slots m) (h : Derives k Γ) :
    (h.compile ρ v).program.subst σ = (h.compile (subSlots σ ρ) (subSlots σ v)).program := by
  induction h generalizing v <;>
    simp only [Derives.compile,Recipe.clashAt,Recipe.reflAt,Recipe.replace,Recipe.axAt,
      Recipe.arbitrary,Recipe.unpackAt,Recipe.splitAt,Recipe.witnessAt,Recipe.instanceAt,
      Recipe.doubleAt,Recipe.cutAt,replaceCode,TreeScan.push,Counter.join,Counter.args,
      unpackCode,splitCode,instCode,forceCode,Term.subst_binary,
      Term.subst_zero,Term.subst_one,substLit,subPattern, *,upSlots] <;> first | rfl | rw [upSlots σ v]

theorem subCost (σ : Fin m → Term n) (ρ v : Rename.Slots m) (h : Derives k Γ) :
    (h.compile ρ v).cost.subst σ = (h.compile (subSlots σ ρ) (subSlots σ v)).cost := by
  induction h generalizing v <;>
    simp only [Derives.compile,Recipe.clashAt,Recipe.reflAt,Recipe.replace,Recipe.axAt,
      Recipe.arbitrary,Recipe.unpackAt,Recipe.splitAt,Recipe.witnessAt,Recipe.instanceAt,
      Recipe.doubleAt,Recipe.cutAt,Term.subst_binary,Term.subst_unary,
      Term.subst_one, *] <;> rw [upSlots σ v]

theorem subCounter (σ : Fin m → Term n) (i : Term m) :
    (counter i).subst σ = counter (i.subst σ) := by
  rw [counter,subPattern,litSlots]
  rfl

end Conflict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
