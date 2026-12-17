import TimeTravelZF.CounterBoundTrail
import TimeTravelZF.Maximality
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
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

variable {k : Nat}
open Conflict (subScript subCost)

def skip : Fin (m+1) → Fin (m+2) := Fin.cases 0 (fun j => j.succ.succ)

def call (child : Term (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  child.subst (Fin.cases i σ)

theorem skipEq (child : Term (m+1)) (σ : Fin m → Term n) (i q : Term n) :
    (child.rename skip).subst (Fin.cases i (Fin.cases q σ)) = call child σ i := by
  rw [Term.subst_rename]
  unfold call
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

def iterate (base : Term m) (step : Term (m+2)) (σ : Fin m → Term n) (i : Term n) :=
  Term.app (.recNat (Test.term base) (Test.term step)) (Fin.cases i σ)

def initEq (z : Term m) (s : Term (m+2)) (σ : Fin m → Term n) :
    Proof Δ (.eq (iterate z s σ .zero) (z.subst σ)) :=
  Proof.eqTrans (.equation (.recZero _ _ σ)) (Test.termEq σ z)

def succEq (z : Term m) (s : Term (m+2)) (σ : Fin m → Term n) (i : Term n) :
    Proof Δ (.eq (iterate z s σ (.unary .succ i))
      (s.subst (Fin.cases i (Fin.cases (iterate z s σ i) σ)))) :=
  Proof.eqTrans (.equation (.recSucc _ _ σ i)) (Test.termEq _ s)

theorem subIterate (τ : Fin n → Term k) (z : Term m) (s : Term (m+2))
    (σ : Fin m → Term n) (i : Term n) :
    (iterate z s σ i).subst τ = iterate z s (fun j => (σ j).subst τ) (i.subst τ) := by
  unfold iterate
  rw [Term.subst]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

def program (c : Term (m+1)) :=
  grow (.var 0) (c.rename skip) (.var 1)
def lengthStep (t : Term (m+1)) :=
  longer (.var 0) (t.rename skip) (.var 1)

def script (c : Term (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  iterate (seed m).program (program c) σ i

def total (t : Term (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  iterate (seed m).cost (lengthStep t) σ i

def firstScript (c : Term (m+1)) (σ : Fin m → Term n) :
    Proof Δ (.eq (script c σ .zero) (seed n).program) := by
  have h := initEq (Δ := Δ) (seed m).program (program c) σ
  simp only [seed,subScript] at h
  rw [Conflict.litSlots σ,show Conflict.subSlots σ (slots .zero) = slots .zero from
    funext (fun _ => Term.subst_zero σ)] at h
  exact h

def firstTotal (t : Term (m+1)) (σ : Fin m → Term n) :
    Proof Δ (.eq (total t σ .zero) (seed n).cost) := by
  have h := initEq (Δ := Δ) (seed m).cost (lengthStep t) σ
  simp only [seed,subCost] at h
  rw [Conflict.litSlots σ,show Conflict.subSlots σ (slots .zero) = slots .zero from
    funext (fun _ => Term.subst_zero σ)] at h
  exact h

def nextScript (c : Term (m+1)) (σ : Fin m → Term n) (i : Term n) :
    Proof Δ (.eq (script c σ (.unary .succ i)) (grow i (call c σ i) (script c σ i))) := by
  have h := succEq (Δ := Δ) (seed m).program (program c) σ i
  unfold program at h
  rw [subGrow,skipEq] at h
  exact h

def nextTotal (t : Term (m+1)) (σ : Fin m → Term n) (i : Term n) :
    Proof Δ (.eq (total t σ (.unary .succ i)) (longer i (call t σ i) (total t σ i))) := by
  have h := succEq (Δ := Δ) (seed m).cost (lengthStep t) σ i
  unfold lengthStep at h
  rw [subLonger,skipEq] at h
  exact h

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
