import TimeTravelZF.BoundaryHistoryTest
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

theorem seriesSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (N h u i : Term n) (len : Nat) :
    (Series.logAt k N h u i len).subst σ =
      Series.logAt k (N.subst σ) (h.subst σ) (u.subst σ) (i.subst σ) len ∧
    (Series.body k N h u i len).subst σ =
      Series.body k (N.subst σ) (h.subst σ) (u.subst σ) (i.subst σ) len := by
  induction len with
  | zero => exact ⟨rfl,rfl⟩
  | succ len ih =>
    have tagEq : (Series.flag (n := n) len).subst σ = Series.flag len := by
      cases len with
      | zero => exact Term.subst_zero _
      | succ => exact Term.subst_one _
    constructor
    · change (savedPage (Series.logAt k N h u i len) (Series.body k N h u i len)).subst σ = _
      simp only [Target.savedPage,Term.subst_binary,Term.subst_zero,ih.1,ih.2]
      rfl
    · change (afterBirth k N (Series.logAt k N h u i len) (Series.body k N h u i len)
        (Series.flag len) (roofLabel k (Series.body k N h u i len) i)).subst σ = _
      simp only [afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,pair,fst,
        Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,tagEq,ih.1,ih.2]
      rfl

def valid (k : Nat) (g i : Term n) := ready k (header g) (row g i)
def assertion (k : Nat) (g i : Term n) :=
  Formula.imp (valid k g .zero) (.imp (Inputs.passes (test k) i g) (valid k g i))

theorem validFree (k : Nat) (g i : Term n) : QuantifierFree (valid k g i) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))

set_option maxHeartbeats 1600000 in
theorem validSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (g i : Term n) :
    (valid k g i).subst σ = valid k (g.subst σ) (i.subst σ) := by
  have logs := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).1
  have boards := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).2
  simp only [valid,ready,header,chargedBody,Target.body,Target.pair,dots0,graph0,marks0,fuel0,pin0,origin,row,pageAt,Env.get,resultAt,Deduction.state,Reserve.state,
    slot,time,Series.handle,companions,mem,pair,Return.ordinary,dot,Return.same,inBoard,width,
    Internal.lower,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    logs,boards]

theorem assertionSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (g i : Term n) :
    (assertion k g i).subst σ = assertion k (g.subst σ) (i.subst σ) := by
  simp only [assertion,Formula.subst,validSubst,Inputs.passes,Inputs.bad,Term.subst_binary,
    Term.subst_zero]

def advance (ih : Proof Δ (assertion k g i)) :
    Proof Δ (assertion k g (.unary .succ i)) := by
  refine .impIntro (.impIntro ?_)
  let Γ := Inputs.passes (test k) (.unary .succ i) g :: valid k g .zero :: Δ
  have ok : Proof Γ (Inputs.passes (test k) (.unary .succ i) g) := assumeEq
  have before := Proof.impElim (PRA.under _ (PRA.under _ ih))
    (.logical (.premise (.succ .zero)) : Proof Γ (valid k g .zero))
  exact next (.impElim before (Inputs.previous ok)) (read (Inputs.lastTest ok))

/-- The induction variable ranges over coded table lengths inside PRA.
A row check concerns the actual move and the new register values only. -/
def allRows (k : Nat) (g i : Term n) : Proof Δ (assertion k g i) := by
  let A := assertion k (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (validFree _ _ _) (.imp (.eq _ _) (validFree _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,assertionSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,assertionSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,assertionSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
