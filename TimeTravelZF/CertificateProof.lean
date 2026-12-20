import TimeTravelZF.CertificateSyntax
import TimeTravelZF.Closure
import TimeTravelZF.ProgramEval

/-! Codes for deductions checked against an expected sequent. In arithmetic
subtrees each node supplies its full sequent. This permits bottom-up
checking even when the context grows under a hypothetical deduction. -/

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open PRLogic Coding
variable {n : Nat} {Δ : List (Formula n)} {A : Formula n}

def position : {Δ : List (Formula n)} → Position Δ A → Nat
  | _, .zero => 0
  | _, .succ i => (position i).succ

def context : List (Formula n) → Nat
  | [] => 0
  | B :: Γ => node (formula B) (context Γ)

def sequent (Γ : List (Formula n)) (B : Formula n) :=
  node n (node (context Γ) (formula B))

def annotated (Γ : List (Formula n)) (A : Formula n) (rule data : Nat) := node (sequent Γ A) (node rule data)

def logic : {n : Nat} → {Δ : List (Formula n)} → {A : Formula n} → Derivation Δ A → Nat
  | _, Γ@_, X@_, .premise i => annotated Γ X 0 (position i)
  | _, Γ@_, X@_, .impIntro h => annotated Γ X 1 (logic h)
  | _, Γ@_, X@_, .impElim h a => annotated Γ X 2 (node (logic h) (logic a))
  | _, Γ@_, X@_, .conjLeft h => annotated Γ X 3 (logic h)
  | _, Γ@_, X@_, .conjRight h => annotated Γ X 4 (logic h)
  | _, Γ@_, X@_, .allIntro h => annotated Γ X 5 (logic h)
  | _, Γ@_, _, .allElim (A := B) x h => annotated Γ (B.instantiate x) 6 (node (term x) (logic h))
  | _, Γ@_, X@_, .exElim h a => annotated Γ X 7 (node (logic h) (logic a))

def equation : PRA.Equation A → Nat
  | .zero _ => 0
  | .proj _ _ => 1
  | .comp _ _ _ => 2
  | .recZero _ _ _ => 3
  | .recSucc _ _ _ _ => 4

def arithmetic : {n : Nat} → {Δ : List (Formula n)} → {A : Formula n} → PRA.Proof Δ A → Nat
  | _, _, _, .logical h => logic h
  | _, Γ@_, X@_, .equation e => annotated Γ X 8 (equation e)
  | _, Γ@_, X@_, .impIntro h => annotated Γ X 1 (arithmetic h)
  | _, Γ@_, X@_, .impElim h a => annotated Γ X 2 (node (arithmetic h) (arithmetic a))
  | _, Γ@_, X@_, .absurd h => annotated Γ X 9 (arithmetic h)
  | _, Γ@_, X@_, .peirce => annotated Γ X 10 0
  | _, Γ@_, X@_, .conjIntro h a => annotated Γ X 11 (node (arithmetic h) (arithmetic a))
  | _, Γ@_, X@_, .conjLeft h => annotated Γ X 3 (arithmetic h)
  | _, Γ@_, X@_, .conjRight h => annotated Γ X 4 (arithmetic h)
  | _, Γ@_, X@_, .allIntro h => annotated Γ X 5 (arithmetic h)
  | _, Γ@_, _, .allElim (A := B) x h => annotated Γ (B.instantiate x) 6 (node (term x) (arithmetic h))
  | _, Γ@_, X@_, .exIntro x h => annotated Γ X 12 (node (term x) (arithmetic h))
  | _, Γ@_, X@_, .exElim h a => annotated Γ X 7 (node (arithmetic h) (arithmetic a))
  | _, Γ@_, X@_, .refl _ => annotated Γ X 13 0
  | _, Γ@_, _, .replace (y := y) B h a => annotated Γ (B.instantiate y) 14 (node (formula B) (node (arithmetic h) (arithmetic a)))
  | _, Γ@_, X@_, .succNotZero _ => annotated Γ X 15 0
  | _, Γ@_, X@_, .succInj _ _ => annotated Γ X 16 0
  | _, Γ@_, X@_, .induction _ _ h a => annotated Γ X 17 (node (arithmetic h) (arithmetic a))

variable {L : HistoryInduction.Language}

def generalization (Γ : List (Formula n)) (child : Nat) :=
  match Γ with
  | [] => node 4 child
  | _ :: _ => node 5 (node (context Γ) child)

def deduction : {n : Nat} → {Δ : List (Formula n)} → {A : Formula n} →
    HistoryInduction.Proof L Δ A → Nat
  | _, Γ, B, .arithmetic h => node 0 (node (sequent Γ B) (arithmetic h))
  | _, Γ, _, .ti F => node 1 (node (sequent Γ (HistoryInduction.instanceFor L F))
      (node (term F.budgetPred) (formula F.property)))
  | _, _, _, .impIntro h => node 2 (deduction h)
  | _, _, _, .mp (A := B) h a => node 3 (node (formula B) (node (deduction h) (deduction a)))
  | _, Γ, _, .allIntro h => generalization Γ (deduction h)

open Program Stopping

/-- Tag 4 is universal introduction on deductions and universal binding
on formulas. Both operations iterate the very same numerical program. -/
def closeProgram : Program 2 := .recNat (.proj 0) (nodeCode.apply₂ (constNat 3 4) (.proj 1))

def wrap (m x : Nat) := closeProgram.eval (two m x)

theorem wrapZero (x : Nat) : wrap 0 x = x := rfl

theorem wrapSucc (m x : Nat) : wrap (m+1) x = node 4 (wrap m x) := by
  change (nodeCode.apply₂ (constNat 3 4) (.proj 1)).eval (three m (wrap m x) x) = _
  rw [app₂,eval_nodeCode,eval_constNat,project,second₃]

theorem wrapInner (m x : Nat) : wrap (m+1) x = wrap m (node 4 x) := by
  induction m with
  | zero => rw [wrapSucc,wrapZero,wrapZero]
  | succ m ih => rw [wrapSucc,ih,← wrapSucc]

theorem closeFormula (A : Formula n) : formula (Formula.close n A) = wrap n (formula A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Formula.close,ih,wrapInner,formula]

theorem closeDeduction (h : HistoryInduction.Proof L [] A) :
    deduction h.close = wrap n (deduction h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change deduction (HistoryInduction.Proof.close (.allIntro h)) = _
    rw [ih,wrapInner,deduction,generalization]

end TimeTravelZF.Arithmetic.Certificate