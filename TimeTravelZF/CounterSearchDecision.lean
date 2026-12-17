import TimeTravelZF.CounterSearchProof
import TimeTravelZF.SpecializeProof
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

variable {B : Formula m} {D : Formula (n+1)}

/-- The test for a body compiled once at variables can be invoked
on any list of terms, even in a larger proof context. -/
def specialize (c : Decision B) (σ : Fin m → Term n) :
    Test.Reflects σ c.test (B.subst σ) where
  give {Γ} h := by
    have u : Proof [] (.imp B (.eq (.app c.test Term.var) .one)) :=
      .impIntro (c.correct.give (.logical (.premise .zero)))
    have v := Specialize.closed (Δ := Γ) σ u
    rw [Formula.subst,Formula.subst,Term.subst_one] at v
    exact .impElim v h
  take {Γ} h := by
    have u : Proof [] (.imp (.eq (.app c.test Term.var) .one) B) :=
      .impIntro (c.correct.take assumeEq)
    have v := Specialize.closed (Δ := Γ) σ u
    rw [Formula.subst,Formula.subst,Term.subst_one] at v
    exact .impElim v h

def guarded (t : Term n) (D : Formula (n+1)) :=
  Formula.conj (Branch.smaller (.var 0) (rise t)) D

theorem openGuard (t i : Term n) (D : Formula (n+1)) :
    (guarded t D).instantiate i = Formula.conj (Branch.smaller i t) (D.instantiate i) := by
  simp only [guarded,Branch.smaller,Formula.instantiate,Formula.subst,nonzeroTerm,Formula.neg,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]

def witness (c : Decision D) (h : Proof Δ (found c.test Term.var t)) :
    Proof Δ ((guarded t D).instantiate (answer c.test Term.var t)) := by
  rw [openGuard]
  have v := sound h
  exact .conjIntro (diffLive (.conjLeft v))
    ((specialize c (Fin.cases (answer c.test Term.var t) Term.var)).take (.conjRight v))

def toExistence (c : Decision D) (h : Proof Δ (found c.test Term.var t)) :
    Proof Δ (.ex (guarded t D)) :=
  .exIntro _ (witness c h)

theorem raisedFound (C : Program (n+1)) (t : Term n) :
    (found C Term.var t).weaken = found C (fun i => .var i.succ) (rise t) := by
  unfold found nonzeroTerm Formula.neg Formula.weaken
  rw [Formula.rename,Formula.rename,Formula.rename,Term.rename_zero]
  have e : (scan C Term.var t).rename Fin.succ = scan C (fun i => .var i.succ) (rise t) := by
    unfold scan
    rw [Term.rename]
    congr 1
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]

def ofExistence (c : Decision D) (h : Proof Δ (.ex (guarded t D))) :
    Proof Δ (found c.test Term.var t) := by
  refine .exElim h ?_
  rw [raisedFound]
  have u : Proof (guarded t D :: Δ.map Formula.weaken) (guarded t D) :=
    .logical (.premise .zero)
  refine complete (j := .var 0) (bigger (.conjLeft u)) ?_
  have e : (Fin.cases (Term.var 0) (fun i => Term.var i.succ) : Fin (n+1) → Term (n+1)) = Term.var := by
    funext j
    cases j using Fin.cases <;> rfl
  unfold passes check
  rw [e]
  exact c.correct.give (.conjRight u)

def decision (t : Term n) (c : Decision D) : Decision (.ex (guarded t D)) :=
  let r := (Decision.equality (scan c.test Term.var t) .zero).neg
  ⟨r.test,functor r⟩
where
  functor (r : Decision (found c.test Term.var t)) :
      Test.Reflects Term.var r.test (.ex (guarded t D)) :=
    ⟨fun h => r.correct.give (ofExistence c h),fun h => toExistence c (r.correct.take h)⟩

end Search
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
