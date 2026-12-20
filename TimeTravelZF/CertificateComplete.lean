import TimeTravelZF.CertificateSoundness

/-! Every constructor of the two arithmetic calculi is accepted. Together
with soundness of the numerical table this removes the last parameter
from the history-induction checker. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding

variable {n : Nat} {Γ : List (Formula n)} {A : Formula n}

theorem accepted {j d : Nat} (lt : j < 18) (h : Pass (tests j) proofStep Γ A j d) :
    out proofStep (annotated Γ A j d) = sequent Γ A :=
  assemble (tests := tests) lt h

theorem logicalComplete (d : Derivation Γ A) :
    out proofStep (logic d) = sequent Γ A := by
  induction d with
  | premise i =>
    rw [logic]
    exact accepted (by decide) (premisePass.mpr (pickPosition i))
  | impIntro _ h => rw [logic]; exact accepted (by decide) (emitIntro h)
  | impElim _ _ l r => rw [logic]; exact accepted (by decide) (emitMP l r)
  | conjLeft _ h => rw [logic]; exact accepted (by decide) (emitFst h)
  | conjRight _ h => rw [logic]; exact accepted (by decide) (emitSnd h)
  | allIntro _ h => rw [logic]; exact accepted (by decide) (emitAll h)
  | allElim x _ h => rw [logic]; exact accepted (by decide) (emitApply x h)
  | exElim _ _ l r => rw [logic]; exact accepted (by decide) (emitCase l r)

theorem proofComplete : complete proofStep := by
  intro m Δ B d
  change out proofStep (arithmetic d) = sequent Δ B
  induction d with
  | logical h => exact logicalComplete h
  | equation e => rw [arithmetic]; exact accepted (by decide) (Equations.emitEquation e)
  | impIntro _ h => rw [arithmetic]; exact accepted (by decide) (emitIntro h)
  | impElim _ _ l r => rw [arithmetic]; exact accepted (by decide) (emitMP l r)
  | absurd _ h => rw [arithmetic]; exact accepted (by decide) (absurdPass.mpr h)
  | peirce => rw [arithmetic]; exact accepted (by decide) emitPeirce
  | conjIntro _ _ l r => rw [arithmetic]; exact accepted (by decide) (emitAnd l r)
  | conjLeft _ h => rw [arithmetic]; exact accepted (by decide) (emitFst h)
  | conjRight _ h => rw [arithmetic]; exact accepted (by decide) (emitSnd h)
  | allIntro _ h => rw [arithmetic]; exact accepted (by decide) (emitAll h)
  | allElim x _ h => rw [arithmetic]; exact accepted (by decide) (emitApply x h)
  | exIntro x _ h => rw [arithmetic]; exact accepted (by decide) (emitPack x h)
  | exElim _ _ l r => rw [arithmetic]; exact accepted (by decide) (emitCase l r)
  | refl x => rw [arithmetic]; exact accepted (by decide) (emitRefl x)
  | replace C _ _ l r =>
    rw [arithmetic]
    exact accepted (by decide) (substPrograms.emitReplace (A := C) l r)
  | succNotZero x => rw [arithmetic]; exact accepted (by decide) (emitNotZero x)
  | succInj x y => rw [arithmetic]; exact accepted (by decide) (emitInj x y)
  | induction C free _ _ l r =>
    rw [arithmetic]
    exact accepted (by decide) (substPrograms.emitInduction free l r)

end TimeTravelZF.Arithmetic.Certificate.Base

namespace TimeTravelZF.Arithmetic.Certificate
open PRLogic Program Stopping HistoryInduction

def rules (L : Language) := TI.rules L (Base.checker Base.proofStep)
def verify (L : Language) : Program 3 := (rules L).verify

theorem rulesExact (L : Language) : Scan.Rules.Exact L (rules L) :=
  Base.exact L Base.proofSound Base.proofComplete

theorem verifyIff (L : Language) {n : Nat} (A : Formula n) (p : Nat) :
    (verify L).eval (three n (formula A) p) = 1 ↔
      ∃ d : HistoryInduction.Proof L [] A, p = deduction d :=
  (rulesExact L).verifies A p

theorem verifyProof {L : Language} {n : Nat} {A : Formula n}
    (d : HistoryInduction.Proof L [] A) :
    (verify L).eval (three n (formula A) (deduction d)) = 1 :=
  (verifyIff L A _).mpr ⟨d,rfl⟩

end TimeTravelZF.Arithmetic.Certificate