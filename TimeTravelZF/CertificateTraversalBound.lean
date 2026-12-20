import TimeTravelZF.CertificateTraversalStep

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Traversal
open Program Stopping Coding PRLogic Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open TupleCode (first rest call loop firstEval restEval predEval runEval)
open Pattern (eval consEval numeralEval)
open GroupCode (unaryEval)
open ObjectCode (ternaryEval)
variable {n : Nat} {ρ : Fin n → Nat} {x y z : Term n} {i j r t a b c s k v : Nat}



def cost : Nat → Nat
  | 0 => 1
  | i+1 => cost i + cost i + 3

theorem more (i : Nat) : cost i ≤ cost (i+1) := by rw [cost]; omega
theorem mono {i j : Nat} (h : i ≤ j) : cost i ≤ cost j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (more _)

def update : Program 2 := add.apply₂ (add.apply₂ (.proj 1) (.proj 1)) (constNat 2 3)
def count := Target.iterate 1 update
theorem updateEq (i b : Nat) : update.eval (two i b) = b+b+3 := by
  rw [update,app₂,eval_add,app₂,eval_add,eval_constNat,Program.project]
  rfl

theorem countEq (i : Nat) : call count i = cost i := by
  unfold call count
  induction i with
  | zero => exact Target.iterZero 1 update
  | succ i ih => rw [Target.iterSucc,updateEq,ih,cost]

theorem chain (f : Program 1) (a b x : Nat) :
    loop f (a+b) x = loop f b (loop f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,TupleCode.advance,ih,TupleCode.advance f b]

namespace Rules
variable {f : Rules} {e d g : Nat}
def Complete (f : Rules) (e s y : Nat) :=
  ∀ k, ∃ b, b ≤ cost e ∧ loop f.step b (visit s k) = done y k

theorem leaf (h : call f.degree s = 0) (eq : f.result s 0 0 = v) : f.Complete e s v := by
  intro k
  refine ⟨1,mono (Nat.zero_le e),?_⟩
  change call f.step (visit s k) = _
  rw [visitEq,h,ite_eq_left rfl,eq]

theorem unary (h : call f.degree s = 1) (lt : d < e)
    (l : f.Complete d (call f.left s) a) (eq : f.result s a 0 = v) : f.Complete e s v := by
  intro k
  obtain ⟨i,hi,hl⟩ := l (save s k)
  refine ⟨i+1+1, Nat.le_trans ?_ (mono lt), ?_⟩
  · rw [cost]; omega
  rw [TupleCode.advance,TupleCode.enter,visitEq,h,ite_eq_right (by decide),hl,afterLeft,h,ite_eq_left rfl,eq]

theorem binary (h : call f.degree s = 2) (lt : d < e) (rt : g < e)
    (l : f.Complete d (call f.left s) a) (r : f.Complete g (call f.right s) b)
    (eq : f.result s a b = v) : f.Complete e s v := by
  intro k
  obtain ⟨i,hi,hl⟩ := l (save s k)
  obtain ⟨j,hj,hr⟩ := r (hold s a k)
  refine ⟨i+1+1+j+1, ?_, ?_⟩
  · cases e with
    | zero => omega
    | succ e =>
      have hi' := Nat.le_trans hi (mono (Nat.le_of_lt_succ lt))
      have hj' := Nat.le_trans hj (mono (Nat.le_of_lt_succ rt))
      rw [cost]; omega
  rw [TupleCode.advance,chain,TupleCode.advance f.step (i+1),TupleCode.enter,visitEq,h,ite_eq_right (by decide),
    hl,afterLeft,h,ite_eq_right (by decide),hr,afterRight,eq]

theorem pad (f : Rules) (j v : Nat) : loop f.step j (done v 0) = done v 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [TupleCode.advance,ih,doneEq]; rfl

theorem finish (h : f.Complete e s v) : loop f.step (cost e) (visit s 0) = done v 0 := by
  obtain ⟨i,hi,he⟩ := h 0
  rw [← Nat.add_sub_of_le hi, chain, he, pad]

def execute (f : Rules) : Program 2 :=
  Test.term (first (rest (.binary (TupleCode.run f.step) (.unary count (.var 0))
    (push (.var 1) .zero))))
theorem correct (h : f.Complete e s v) : f.execute.eval (two e s) = v := by
  unfold execute
  change eval (two e s) (first (rest (.binary (TupleCode.run f.step) (.unary count (.var 0))
    (push (.var 1) .zero)))) = v
  have h₁ : eval (two e s) (.var 1) = s := rfl
  rw [firstEval,restEval,runEval,unaryEval,GroupCode.varEq,countEq,pushEval,h₁,zero,
    finish h,done,sndNode,fstNode]

end Rules
end TimeTravelZF.Arithmetic.Certificate.Traversal