import TimeTravelZF.CounterSearchStep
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

def valid (C : Program (m+1)) (σ : Fin m → Term n) (i : Term n) :=
  Formula.conj (Internal.lower i (.unary .succ (answer C σ i))) (passes C σ (answer C σ i))

/-- Keeping j free avoids an existential or universal quantifier
in the induction formula. -/
def invariant (C : Program (m+1)) (σ : Fin m → Term n) (j i : Term n) :=
  Formula.conj (.imp (found C σ i) (valid C σ i))
    (.imp (Internal.lower i (.unary .succ j)) (.imp (passes C σ j) (found C σ i)))

theorem free (C : Program (m+1)) (σ : Fin m → Term n) (j i : Term n) :
    QuantifierFree (invariant C σ j i) :=
  .conj (.imp (.imp (.eq _ _) .falsum) (.conj (.eq _ _) (.eq _ _)))
    (.imp (.eq _ _) (.imp (.eq _ _) (.imp (.eq _ _) .falsum)))

def first (C : Program (m+1)) (σ : Fin m → Term n) (j : Term n) :
    Proof Δ (invariant C σ j .zero) := by
  refine .conjIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (init C σ)))) ?_
  exact .impIntro (.absurd (.impElim (.succNotZero j) (withinZero assumeEq)))

def success (j : Term n) (h : Proof Δ (passes C σ i)) :
    Proof Δ (invariant C σ j (.unary .succ i)) := by
  have e := yes h
  have a : Proof Δ (.eq (answer C σ (.unary .succ i)) i) :=
    (mapOne .pred e).eqTrans (predSucc i)
  have v : Proof Δ (valid C σ (.unary .succ i)) :=
    .conjIntro (replaceBound (.refl _) (mapOne .succ a.symmEq) (withinSelf _)) (passEq a.symmEq h)
  have f := liveEq e.symmEq (Proof.succNotZero _)
  exact .conjIntro (.impIntro (PRA.under _ v)) (.impIntro (.impIntro (PRA.under _ (PRA.under _ f))))

def retain (h : Proof Δ (passes C σ i).neg) (old : Proof Δ (valid C σ i)) :
    Proof Δ (valid C σ (.unary .succ i)) := by
  have e : Proof Δ (.eq (answer C σ i) (answer C σ (.unary .succ i))) :=
    mapOne .pred (no h).symmEq
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ e) (withinNext (.conjLeft old)))
    (passEq e (.conjRight old))

def earlier (h : Proof Δ (passes C σ i).neg) (atJ : Proof Δ (passes C σ j))
    (le : Proof Δ (Internal.lower (.unary .succ i) (.unary .succ j))) :
    Proof Δ (Internal.lower i (.unary .succ j)) := by
  have e := Inst.strip le
  refine bigger (.impIntro (.impElim (PRA.under _ h) (passEq ?_ (PRA.under _ atJ))))
  exact (addZero j).symmEq.eqTrans
    ((mapTwo .add (.refl j) assumeEq.symmEq).eqTrans (PRA.under _ e))

def failureCase (h : Proof Δ (passes C σ i).neg) (ih : Proof Δ (invariant C σ j i)) :
    Proof Δ (invariant C σ j (.unary .succ i)) := by
  refine .conjIntro (.impIntro ?_) (.impIntro (.impIntro ?_))
  · have f : Proof (found C σ (.unary .succ i) :: Δ) (found C σ (.unary .succ i)) :=
      .logical (.premise .zero)
    exact retain (PRA.under _ h) (.impElim (.conjLeft (PRA.under _ ih)) (liveEq (PRA.under _ (no h)) f))
  · let L := Internal.lower (.unary .succ i) (.unary .succ j)
    have a : Proof (passes C σ j :: L :: Δ) (passes C σ j) := assumeEq
    have b : Proof (passes C σ j :: L :: Δ) L := .logical (.premise (.succ .zero))
    have r := earlier (PRA.under _ (PRA.under _ h)) a b
    have old := Proof.impElim (.impElim (.conjRight (PRA.under _ (PRA.under _ ih))) r) a
    exact liveEq (PRA.under _ (PRA.under _ (no h).symmEq)) old

def step (ih : Proof Δ (invariant C σ j i)) :
    Proof Δ (invariant C σ j (.unary .succ i)) :=
  Orient.split (passes C σ i) (success j assumeEq)
    (failureCase (.logical (.premise .zero)) (PRA.under _ ih))

theorem substInv (τ : Fin n → Term k) (C : Program (m+1)) (σ : Fin m → Term n) (j i : Term n) :
    (invariant C σ j i).subst τ =
      invariant C (fun r => (σ r).subst τ) (j.subst τ) (i.subst τ) := by
  simp only [invariant,valid,found,answer,passes,Internal.lower,nonzeroTerm,Formula.neg,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,subCheck,subScan]

def prove (C : Program (m+1)) (σ : Fin m → Term n) (j i : Term n) :
    Proof Δ (invariant C σ j i) := by
  let A := invariant C (fun r => rise (σ r)) (rise j) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (free _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,substInv,dropRise,Term.subst,Fin.cases_zero]
      exact first _ _ _
    · simp only [A,atSuccessor,substInv,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substInv,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim i all

def sound (h : Proof Δ (found C σ i)) : Proof Δ (valid C σ i) :=
  .impElim (.conjLeft (prove C σ .zero i)) h

def complete (le : Proof Δ (Internal.lower i (.unary .succ j))) (h : Proof Δ (passes C σ j)) :
    Proof Δ (found C σ i) :=
  .impElim (.impElim (.conjRight (prove C σ j i)) le) h

end Search
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
