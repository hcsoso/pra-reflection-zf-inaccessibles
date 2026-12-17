import TimeTravelZF.CounterBoundIteration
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

namespace Search
variable {k : Nat} {C : Program (m+1)} {σ : Fin m → Term n}

/-- Zero means no hit. A positive result stores one plus the
last successful index, so a hit at zero is distinguishable. -/
def check (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  Term.app C (Fin.cases i σ)

def passes (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  Formula.eq (check C σ i) .one

def probe (C : Program (m+1)) : Program (m+2) :=
  Test.term (.app C (fun j => .var (skip j)))

def update (C : Program (m+1)) :=
  ifOne (probe C) (succ.apply₁ (.proj 0)) (.proj 1)

def scan (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  Term.app (.recNat (.zero m) (update C)) (Fin.cases i σ)

def found (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  nonzeroTerm (scan C σ i)

def answer (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  Term.unary .pred (scan C σ i)

theorem subCheck (τ : Fin n → Term k) (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :
    (check C σ i).subst τ = check C (fun j => (σ j).subst τ) (i.subst τ) := by
  unfold check
  rw [Term.subst]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

theorem subScan (τ : Fin n → Term k) (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :
    (scan C σ i).subst τ = scan C (fun j => (σ j).subst τ) (i.subst τ) :=
  subCheck τ (.recNat (.zero m) (update C)) σ i

def exchange (C : Program (m+1)) (σ : Fin m → Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (check C σ i) (check C σ j)) := by
  refine Proof.replaceArgs (xs := Fin.cases i σ) (.refl _) ?_
  intro r
  cases r using Fin.cases with
  | zero => exact e
  | succ r => exact .refl (σ r)

def passEq (e : Proof Δ (.eq i j)) (h : Proof Δ (passes C σ i)) :
    Proof Δ (passes C σ j) := (exchange C σ e).symmEq.eqTrans h

def init (C : Program (m+1)) (σ : Fin m → Term n) :
    Proof Δ (.eq (scan C σ .zero) .zero) :=
  Proof.eqTrans (.equation (.recZero _ _ σ)) (.equation (.zero σ))

def probeArgs (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) : Fin (m+2) → Term n :=
  Fin.cases i (Fin.cases (scan C σ i) σ)

def probeEq (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :
    Proof Δ (.eq (.app (probe C) (probeArgs C σ i)) (check C σ i)) := by
  have e := Test.termEq (Δ := Δ) (probeArgs C σ i) (.app C (fun j => .var (skip j)))
  have a : (Term.app C (fun j => .var (skip j))).subst (probeArgs C σ i) = check C σ i := by
    unfold check
    rw [Term.subst]
    congr 1
    funext j
    cases j using Fin.cases <;> rfl
  rw [a] at e
  exact e

def yes (h : Proof Δ (passes C σ i)) :
    Proof Δ (.eq (scan C σ (.unary .succ i)) (.unary .succ i)) := by
  have e := (probeEq (Δ := Δ) C σ i).eqTrans h
  exact Proof.eqTrans (.equation (.recSucc (.zero m) (update C) σ i))
    (Orient.selectYes e (unaryComp .succ (.proj 0) (probeArgs C σ i)
      (.equation (.proj 0 (probeArgs C σ i)))))

def no (h : Proof Δ (passes C σ i).neg) :
    Proof Δ (.eq (scan C σ (.unary .succ i)) (scan C σ i)) := by
  have e : Proof Δ (Formula.eq (.app (probe C) (probeArgs C σ i)) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((probeEq C σ i).symmEq.eqTrans assumeEq))
  exact Proof.eqTrans (.equation (.recSucc (.zero m) (update C) σ i))
    (Orient.selectNo e (.equation (.proj 1 (probeArgs C σ i))))

end Search
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
