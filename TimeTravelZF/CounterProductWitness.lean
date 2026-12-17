import TimeTravelZF.CounterSumRun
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

namespace ProductWitness
open Numerals Rename

def witnessFor := (Pattern.value 0 0).ex
def among := ((Pattern.mem 0 1).conj (.value 0 0)).ex

def forget : Derives 1 [among,witnessFor.neg] := by
  refine .witness _ (.head _) ?_
  refine .unpack (.mem 0 1) (.value 0 0) (.head _) ?_
  refine .instanceAt (.value 0 0) 0 (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  exact .clash (.value 0 0) (.tail _ (.tail _ (.head _))) (.head _)

def drop (p : Term n) := forget.compile (Numerals.slots p) Term.numeral
def target (p : Term n) := Pattern.code (Numerals.slots p) Term.numeral witnessFor
def inf : Term n := block (Numerals.start .zero) (Numerals.law .zero)
def leaf : Term n := TreeScan.push (.numeral 3) (.numeral ZF.AxiomInstance.infinity.code)

theorem infEq : (inf : Term n) = shapeTerm 0 Term.numeral ZF.infinity := by rfl

def program (p : Term n) := Counter.join inf
  (openCode (Numerals.start .zero) (Numerals.law .zero)
    (Counter.join (existsNum p .zero) (drop p).program (Numerals.script p .zero))) leaf

def cost (p : Term n) := Term.unary .succ (.binary .add
  (.unary .succ (.unary .succ (.unary .succ (.binary .add (drop p).cost (Numerals.total p))))) .one)

/-- Infinity provides an inductive set even when no parameter
environment is available in the recursive branch. -/
def run (p b : Term n) (sc : Proof Δ (inScope d g))
    (no : Proof Δ (present g (negCode (target p)))) :
    Proof Δ (segment (program p) d g b (cost p)) := by
  have fit : Proof Δ (fitsAt d inf) := by
    rw [infEq,show ZF.infinity = ZF.AxiomInstance.infinity.formula from rfl,← closedAxiom (ρ := Term.numeral) (v := Term.numeral) .infinity trivial]
    exact Pattern.scope _ _ (m := 0) (by decide) (fun j e => False.elim (Nat.not_lt_zero j e))
  refine cut fit (openBlock (scopeCons fit sc) (presentHead _ _) ?_) ?_
  · have more := insideScope (scopeCons fit sc) (x := Numerals.start .zero)
      (y := Numerals.law .zero) (presentHead _ _)
    have good := available p more (w := .zero) (presentHead _ _)
    refine cut good ?_ (refuteDenial _ (scopeCons (negateFit good) more)
      (presentTail _ (presentHead _ _)) (presentTail _ (presentTail _ (presentHead _ _))) (presentHead _ _))
    have s : Supply Δ (Numerals.slots p) Term.numeral g [witnessFor.neg] := .cons no .nil
    have lifted := Task.preserve (s.keep inf) (Numerals.start .zero) (Numerals.law .zero)
    have e : Proof Δ (.eq (existsNum p .zero) (Pattern.code (Numerals.slots p) Term.numeral among)) :=
      mapTwo .nodeCode (.refl _) (joinEq (.refl _) (resultZero p))
    refine (drop p).run _ ?_ (scopeCons good more)
      (.cons (memTransport (.refl _) e.symmEq (presentHead _ _)) (lifted.keep _))
    have cov : Clauses.Covers Δ d 0 Term.numeral := fun j e => False.elim (Nat.not_lt_zero j e)
    simpa only [Rename.extendNumerals] using cov.more
  · rw [infEq]
    exact axiomLeaf .infinity trivial _ _ (presentHead _ _)

theorem subTarget (σ : Fin m → Term n) (p : Term m) :
    (target p).subst σ = target (p.subst σ) := by
  unfold target
  rw [subPattern,litSlots]
  rfl

theorem subProgram (σ : Fin m → Term n) (p : Term m) :
    (program p).subst σ = program (p.subst σ) := by
  simp only [program,Counter.join,Counter.args,TreeScan.push,openCode,inf,leaf,Numerals.start,
    Numerals.law,block,existsNum,Numerals.body,memAt,num,Numerals.base,existsCode,sourceJoin,joinCode,
    tagTerm,Numerals.script,Term.subst_binary,Term.subst_unary,Term.subst_zero,substLit,
    substShape,drop,subScript,Numerals.slots]
  rw [litSlots σ]
  rfl

theorem subLength (σ : Fin m → Term n) (p : Term m) :
    (cost p).subst σ = cost (p.subst σ) := by
  simp only [cost,drop,subCost,Numerals.total,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero]
  rw [litSlots σ]
  rfl

end ProductWitness
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
