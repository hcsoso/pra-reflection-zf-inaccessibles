import TimeTravelZF.CertificateBundleFamily

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}

def front (t : Term n) (xs : Fin m → Term n) : Fin (m+1) → Term n := Fin.cases t xs
def shifted (xs : Fin m → Term n) := fun i => up (xs i)

def frontOk (ht : Proof Δ (expression w t)) (v : ∀ i, Proof Δ (expression w (xs i))) :
    ∀ i, Proof Δ (expression w (front t xs i)) :=
  fun i => Fin.cases ht v i

def shiftOk (v : ∀ i, Proof Δ (expression w (xs i))) :
    ∀ i, Proof Δ (expression (.unary .succ w) (shifted xs i)) :=
  fun i => Instancing.shiftOk (v i)

def alignDepth (l : Stable Δ σ) (r : Stable Δ τ) (h : EqualAt Δ σ τ)
    (d : Nat) (i : Fin m) : Proof Δ (.eq (σ d i) (τ d i)) :=
  (Standard.raiseExpr l d (.var i)).symmEq.eqTrans
    ((mapTwo Substitution.raise (.refl _) (h i)).eqTrans (Standard.raiseExpr r d (.var i)))

def oneDown (l : Stable Δ σ) : Stable Δ (fun d => σ (d+1)) where
  shift d j h i := l.shift (d+1) j (by omega) i
  subst d j h i t := l.subst (d+1) j (by omega) i t

def shifting (l : Stable Δ σ) (r : Stable Δ τ)
    (h : ∀ i, Proof Δ (.eq (up (σ 0 i)) (τ 0 i))) : Acts Δ .shift 0 σ τ := by
  have e : EqualAt Δ (fun d => σ (d+1)) τ := fun i =>
    (l.shift 0 0 (by decide) i).symmEq.eqTrans
      ((Action.shiftTerm _ _).symmEq.eqTrans (h i))
  intro d i
  rw [Nat.zero_add]
  exact (l.shift d d (Nat.le_refl _) i).eqTrans (alignDepth (oneDown l) r e d i)

def opening {ν : Slots n (m+1)} (l : Stable Δ σ) (r : Stable Δ ν)
    (h : ∀ i, Proof Δ (.eq (front t (σ 0) i) (ν 0 i))) :
    Acts Δ (.inst t) 0 (extend σ) ν := by
  have tail : Stable Δ (fun d (i : Fin m) => ν d i.succ) :=
    ⟨fun d j e i => r.shift d j e i.succ,fun d j e i x => r.subst d j e i.succ x⟩
  intro d i
  rw [Nat.zero_add]
  cases i using Fin.cases with
  | zero =>
    have p := Walk.substVar (Δ := Δ) d d t
    simp only [Nat.lt_irrefl,↓reduceIte] at p
    exact p.eqTrans ((mapTwo Substitution.raise (.refl _) (h 0)).eqTrans
      (Standard.raiseExpr r d (.var 0)))
  | succ i =>
    exact (l.subst d d (Nat.le_refl _) i t).eqTrans
      (alignDepth l tail (fun j => h j.succ) d i)

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
