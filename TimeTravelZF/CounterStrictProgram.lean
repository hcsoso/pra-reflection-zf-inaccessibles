import TimeTravelZF.CounterStrictRun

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

namespace Strict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h r : Term n}

open Conflict (subSlots subPattern subScript subCost litSlots)

theorem subPair (σ : Fin m → Term n) (x y : Term m) :
    subSlots σ (slots x y) = slots (x.subst σ) (y.subst σ) := by
  funext j
  cases j <;> rfl

theorem subCounter (σ : Fin m → Term n) (x i : Term m) :
    (counter x i).subst σ = counter (x.subst σ) (i.subst σ) := by
  unfold counter miss
  rw [subPattern,subPair,litSlots]
  simp only [index,Term.subst_binary,Term.subst_unary]

theorem subIndex (σ : Fin m → Term n) (x i : Term m) :
    (index x i).subst σ = index (x.subst σ) (i.subst σ) := by
  simp only [index,Term.subst_binary,Term.subst_unary]

theorem subGrow (σ : Fin m → Term n) (x i q : Term m) :
    (grow x i q).subst σ = grow (x.subst σ) (i.subst σ) (q.subst σ) := by
  simp only [grow,Counter.join,Counter.args,forceCode,TreeScan.push,negCode,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Numerals.substLit,subCounter,nextScript,subScript]
  rw [litSlots σ,subPair,subIndex]

theorem subLonger (σ : Fin m → Term n) (x i t : Term m) :
    (longer x i t).subst σ = longer (x.subst σ) (i.subst σ) (t.subst σ) := by
  simp only [longer,Term.subst_binary,Term.subst_unary,nextScript,subCost]
  rw [litSlots σ,subPair,subIndex]

theorem subSeed (σ : Fin m → Term n) (x : Term m) :
    (seed x).subst σ = seed (x.subst σ) := by
  simp only [seed,Counter.join,TreeScan.push,Counter.args,Conflict.script,Conflict.recursor,
    Term.subst_binary,Term.subst_zero,Numerals.substLit,Conflict.subCounter,initialScript,subScript]
  rw [litSlots σ,subPair]

theorem subStart (σ : Fin m → Term n) (x : Term m) :
    (cost x).subst σ = cost (x.subst σ) := by
  simp only [cost,Conflict.total,Conflict.recursor,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,initialScript,subCost]
  rw [litSlots σ,subPair]

def recursor (z : Term 1) (s : Term 3) (x i : Term n) :=
  Term.binary (.recNat (Test.term z) (Test.term s)) i x

def baseEq (z : Term 1) (s : Term 3) (x : Term n) :
    Proof Δ (.eq (recursor z s x .zero) (z.subst (Fin.cases x Fin.elim0))) :=
  (recBase x _ _).eqTrans (Test.termEq _ _)

def stepEq (z : Term 1) (s : Term 3) (x i : Term n) :
    Proof Δ (.eq (recursor z s x (.unary .succ i))
      (s.subst (Fin.cases i (Fin.cases (recursor z s x i) (Fin.cases x Fin.elim0))))) :=
  (recStep i x _ _).eqTrans (Test.termEq _ _)

def script (x i : Term n) := recursor (seed (.var 0)) (grow (.var 2) (.var 0) (.var 1)) x i
def total (x i : Term n) := recursor (cost (.var 0)) (longer (.var 2) (.var 0) (.var 1)) x i

def firstScript (x : Term n) : Proof Δ (.eq (script x .zero) (seed x)) := by
  have h := baseEq (Δ := Δ) (seed (.var 0)) (grow (.var 2) (.var 0) (.var 1)) x
  rw [subSeed] at h
  exact h

def firstTotal (x : Term n) : Proof Δ (.eq (total x .zero) (cost x)) := by
  have h := baseEq (Δ := Δ) (cost (.var 0)) (longer (.var 2) (.var 0) (.var 1)) x
  rw [subStart] at h
  exact h

def nextProgram (x i : Term n) :
    Proof Δ (.eq (script x (.unary .succ i)) (grow x i (script x i))) := by
  have h := stepEq (Δ := Δ) (seed (.var 0)) (grow (.var 2) (.var 0) (.var 1)) x i
  rw [subGrow] at h
  exact h

def nextTotal (x i : Term n) :
    Proof Δ (.eq (total x (.unary .succ i)) (longer x i (total x i))) := by
  have h := stepEq (Δ := Δ) (cost (.var 0)) (longer (.var 2) (.var 0) (.var 1)) x i
  rw [subLonger] at h
  exact h

end Strict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
