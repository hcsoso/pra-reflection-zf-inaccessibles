import TimeTravelZF.CounterBinaryIteration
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

namespace SumRun
open Code (labels subLabels)

def down (x : Term n) := (initialDown false).compile (labels false x .zero) Term.numeral
def start (x : Term n) := initialAdd.compile (labels false x .zero) Term.numeral

def seed (up : Bool) (x : Term n) :=
  if up then Counter.join (Conflict.counter x) (Conflict.script x) (start x).program
  else (down x).program

def cost (up : Bool) (x : Term n) :=
  if up then Term.unary .succ (.binary .add (Conflict.total x) (start x).cost)
  else (down x).cost

def baseRun (up : Bool) (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (Code.claim false up x .zero))) :
    Proof Δ (segment (seed up x) d g b (cost up x)) := by
  have w := memTransport (.refl _) (Code.zero false up x).symmEq h
  cases up
  · exact (down x).run b (fun j e => False.elim (Nat.not_lt_zero j e)) sc (.cons w .nil)
  · have fit := Conflict.fits (Δ := Δ) x d
    exact cut fit (Conflict.refute _ (scopeCons fit sc) (presentHead _ _))
      ((start x).run b (fun j e => False.elim (Nat.not_lt_zero j e))
        (scopeCons (negateFit fit) sc) (.cons (presentHead _ _) (.cons (presentTail _ w) .nil)))

def addition : (up : Bool) → Derives 0 [(bad false up 0 1 2).neg,advanceAdd up]
  | false => addDown
  | true => addUp

def next (up : Bool) (x i : Term n) := (addition up).compile (labels false x i) Term.numeral

def grow (up : Bool) (x i q : Term n) :=
  Counter.join (negCode (Code.claim false up x i)) (next up x i).program
    (forceCode (Code.claim false up x i) q)
def longer (up : Bool) (x i t : Term n) := Term.unary .succ
  (.binary .add (next up x i).cost (.unary .succ t))

def growRun (up : Bool) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (Code.claim false up x (.unary .succ i))))
    (sub : Proof Δ (segment q d (Code.deeper false up x i g) b t)) :
    Proof Δ (segment (grow up x i q) d g b (longer up x i t)) := by
  have a := negateFit (Code.fits (Δ := Δ) false up x i d)
  have w := memTransport (.refl _) (Code.addStep up x i).symmEq h
  refine cut a ((next up x i).run _ (fun j e => False.elim (Nat.not_lt_zero j e))
      (scopeCons a sc) (.cons ?_ (.cons (presentTail _ w) .nil)))
    (double (scopeCons (negateFit a) sc) (presentHead _ _) sub)
  rw [Pattern.code,Code.raw]
  exact presentHead _ _

theorem subGrow (up : Bool) (σ : Fin m → Term n) (x i q : Term m) :
    (grow up x i q).subst σ = grow up (x.subst σ) (i.subst σ) (q.subst σ) := by
  simp only [grow,Counter.join,Counter.args,forceCode,TreeScan.push,negCode,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Numerals.substLit,Code.subCounter,next,subScript]
  rw [litSlots σ,subLabels]

theorem subLonger (up : Bool) (σ : Fin m → Term n) (x i t : Term m) :
    (longer up x i t).subst σ = longer up (x.subst σ) (i.subst σ) (t.subst σ) := by
  simp only [longer,Term.subst_binary,Term.subst_unary,next,subCost]
  rw [litSlots σ,subLabels]

theorem subSeed (up : Bool) (σ : Fin m → Term n) (x : Term m) :
    (seed up x).subst σ = seed up (x.subst σ) := by
  cases up <;> simp only [seed,Bool.false_eq_true,↓reduceIte,Counter.join,TreeScan.push,Counter.args,
    Conflict.script,Conflict.recursor,Term.subst_binary,Term.subst_zero,Numerals.substLit,
    Conflict.subCounter,start,down,subScript] <;> rw [litSlots σ,subLabels,Term.subst_zero]

theorem subStart (up : Bool) (σ : Fin m → Term n) (x : Term m) :
    (cost up x).subst σ = cost up (x.subst σ) := by
  cases up <;> simp only [cost,Bool.false_eq_true,↓reduceIte,Conflict.total,Conflict.recursor,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,start,down,subCost] <;> rw [litSlots σ,subLabels,Term.subst_zero]

def scheme (up : Bool) : Scheme false up where
  seed := seed up
  cost := cost up
  grow := grow up
  longer := longer up
  subSeed := subSeed up
  subStart := subStart up
  subGrow := subGrow up
  subLonger := subLonger up
  baseRun := baseRun up
  growRun := growRun up

def refute (up : Bool) (b : Term n) (sc : Proof Δ (inScope d g))
    (h : Proof Δ (present g (Code.claim false up x y))) :
    Proof Δ (segment ((scheme up).script x y) d g b ((scheme up).total x y)) :=
  (scheme up).refute b sc h

end SumRun
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
