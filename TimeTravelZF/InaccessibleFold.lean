import TimeTravelZF.InaccessibleBatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def packed : Option (Bool × State) → Nat
  | none => 0
  | some (c,s) => node (boolCode c) s.code

def beginBatch := nodeCode.apply₂ (constNat 1 0) rightCode

def promote : Program 1 :=
  ifZero.apply₃ (.proj 0) (constNat 1 0) (nodeCode.apply₂ (constNat 1 1) pred)

theorem promoteOK (r : Option State) :
    promote.eval (Fin.cases (saved r) Fin.elim0) = packed (r.map fun u => (true,u)) := by
  simp only [promote,app₃,app₂,project,Fin.cases_zero,eval_constNat,eval_ifZero,eval_pred,
    eval_nodeCode]
  cases r with
  | none => rfl
  | some s => simp [saved,packed,boolCode]

def stepBatch (make : Program 3) : Program 3 :=
  let prev : Program 3 := .proj 1
  let N := leftCode.apply₁ arg
  let flag := leftCode.apply₁ (pred.apply₁ prev)
  let s := rightCode.apply₁ (pred.apply₁ prev)
  let raw := pairCode.apply₂ flag (.proj 0)
  ifZero.apply₃ prev (constNat 3 0) (promote.apply₁ (make.apply₃ N s raw))

theorem batchSome (make : Program 3) (s : State) (c : Bool) (N i x : Nat) :
    (stepBatch make).eval (three i (packed (some (c,s))) (pair N x)) =
      promote.eval (Fin.cases (make.eval (three N s.code (pair (boolCode c) i))) Fin.elim0) := by
  simp only [stepBatch,arg,packed,node,app₃,app₂,app₁,project,first₃,second₃,last₃,
    eval_constNat,eval_ifZero,Nat.succ_ne_zero,↓reduceIte,eval_pred,Nat.add_sub_cancel,
    eval_leftCode,eval_rightCode,unpair_pair,eval_pairCode]

theorem stepBatchOK (n N i x : Nat) (r : Option (Bool × State)) :
    (stepBatch (birthCode n)).eval (three i (packed r) (pair N x)) =
      packed (more n N i r) := by
  cases r with
  | none => rfl
  | some y =>
    obtain ⟨c,s⟩ := y
    rw [batchSome,birthOK,promoteOK]
    cases e : decodeBirth i with
    | none => simp [more,e]
    | some a =>
      simp only [more,e,bind,Option.bind_some,pure]
      cases birth n N s c a <;> rfl

def batchFold (n : Nat) := Lists.fold beginBatch (stepBatch (birthCode n))

theorem batchFoldOK (n N : Nat) (s : State) (h : Nat) :
    (batchFold n).eval (two h (pair N s.code)) = packed (segment n N s h) := by
  unfold batchFold
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases h with
    | zero =>
      rw [Lists.fold_nil,beginBatch,app₂,eval_constNat,eval_rightCode,unpair_pair,eval_nodeCode,
        segment_zero]
      rfl
    | succ h =>
      obtain ⟨i,j,e⟩ : ∃ i j, h+1 = node i j := ⟨_,_,congrArg Nat.succ (pair_unpair h).symm⟩
      rw [e] at ih ⊢
      rw [Lists.fold_cons,ih _ (right_lt_node _ _),stepBatchOK,segment_node]

end Machine
end TimeTravelZF.Inaccessible
