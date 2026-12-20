import TimeTravelZF.CertificateDescendBinder

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descend
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}

def route {r : Nat} (t u v w : Term (r+1)) : Term (r+1) :=
  let j := first (first (.var (n := r+1) 0))
  choose j t (choose (.unary .pred j) u (choose (.unary .pred (.unary .pred j)) v w))

structure Parts where
  negativeChild : Term 1
  leftChild : Term 1
  rightChild : Term 1
  binderChild : Term 1
  atomic : Term 3
  negative : Term 3
  conjunction : Term 3
  binder : Term 3

def Parts.rules (p : Parts) : Rules where
  degree := Test.term (route .zero .one (.numeral 2) .one)
  left := Test.term (route .zero p.negativeChild p.leftChild p.binderChild)
  right := Test.term p.rightChild
  merge := Test.term (route p.atomic p.negative p.conjunction p.binder)

def single (s : Nat) : Fin 1 → Nat := Fin.cases s Fin.elim0
theorem sEq (s : Nat) : eval (single s) (.var 0) = s := rfl
theorem tEq (s a b : Nat) : eval (three s a b) (.var 0) = s := rfl
theorem aEq (s a b : Nat) : eval (three s a b) (.var 1) = a := rfl
theorem bEq (s a b : Nat) : eval (three s a b) (.var 2) = b := rfl
theorem evalCall (t : Term 1) (s : Nat) : call (Test.term t) s = eval (single s) t := rfl
theorem evalThree (t : Term 3) (s a b : Nat) :
    (Test.term t).eval (three s a b) = eval (three s a b) t := rfl

theorem route0 {r : Nat} {σ : Fin (r+1) → Nat} {t u v w : Term (r+1)} (q : Signed.Atom)
    (h : eval σ (.var 0) = state d k (.atom q) Γ) :
    eval σ (route t u v w) = eval σ t := by
  rw [route]
  simp only [Traversal.select,firstEval,h,state,Signed.Formula.code,fstNode,
    ↓reduceIte]

theorem route1 {r : Nat} {σ : Fin (r+1) → Nat} {t u v w : Term (r+1)}
    (h : eval σ (.var 0) = state d k (.neg A) Γ) :
    eval σ (route t u v w) = eval σ u := by
  rw [route]
  simp only [Traversal.select,firstEval,predEval,h,state,Signed.Formula.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

theorem route2 {r : Nat} {σ : Fin (r+1) → Nat} {t u v w : Term (r+1)}
    (h : eval σ (.var 0) = state d k (.conj A B) Γ) :
    eval σ (route t u v w) = eval σ v := by
  rw [route]
  simp only [Traversal.select,firstEval,predEval,h,state,Signed.Formula.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

theorem route3 {r : Nat} {σ : Fin (r+1) → Nat} {t u v w : Term (r+1)}
    (h : eval σ (.var 0) = state d k (.ex A) Γ) :
    eval σ (route t u v w) = eval σ w := by
  rw [route]
  simp only [Traversal.select,firstEval,predEval,h,state,Signed.Formula.code,fstNode,
    Nat.reduceSub,reduceCtorEq,↓reduceIte]

namespace Parts
variable (p : Parts) (d : Bool) (k : Nat) (Γ : Ctx)
theorem degree0 (q : Signed.Atom) : call p.rules.degree (state d k (.atom q) Γ) = 0 := by
  unfold rules
  dsimp only
  rw [evalCall,route0 q (sEq (state d k (.atom q) Γ))]
  rfl
theorem merge0 (q : Signed.Atom) (a b : Nat) : p.rules.result (state d k (.atom q) Γ) a b =
    eval (three (state d k (.atom q) Γ) a b) p.atomic := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,route0 q (tEq (state d k (.atom q) Γ) a b)]

theorem degree1 : call p.rules.degree (state d k (.neg A) Γ) = 1 := by
  unfold rules
  dsimp only
  rw [evalCall,route1 (sEq (state d k (.neg A) Γ))]
  rfl
theorem left1 : call p.rules.left (state d k (.neg A) Γ) =
    eval (single (state d k (.neg A) Γ)) p.negativeChild := by
  unfold rules
  dsimp only
  rw [evalCall,route1 (sEq (state d k (.neg A) Γ))]
theorem merge1 (a b : Nat) : p.rules.result (state d k (.neg A) Γ) a b =
    eval (three (state d k (.neg A) Γ) a b) p.negative := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,route1 (tEq (state d k (.neg A) Γ) a b)]

theorem degree2 : call p.rules.degree (state d k (.conj A B) Γ) = 2 := by
  unfold rules
  dsimp only
  rw [evalCall,route2 (sEq (state d k (.conj A B) Γ))]
  exact numeralEval _ _
theorem left2 : call p.rules.left (state d k (.conj A B) Γ) =
    eval (single (state d k (.conj A B) Γ)) p.leftChild := by
  unfold rules
  dsimp only
  rw [evalCall,route2 (sEq (state d k (.conj A B) Γ))]
theorem merge2 (a b : Nat) : p.rules.result (state d k (.conj A B) Γ) a b =
    eval (three (state d k (.conj A B) Γ) a b) p.conjunction := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,route2 (tEq (state d k (.conj A B) Γ) a b)]

theorem degree3 : call p.rules.degree (state d k (.ex A) Γ) = 1 := by
  unfold rules
  dsimp only
  rw [evalCall,route3 (sEq (state d k (.ex A) Γ))]
  rfl
theorem left3 : call p.rules.left (state d k (.ex A) Γ) =
    eval (single (state d k (.ex A) Γ)) p.binderChild := by
  unfold rules
  dsimp only
  rw [evalCall,route3 (sEq (state d k (.ex A) Γ))]
theorem merge3 (a b : Nat) : p.rules.result (state d k (.ex A) Γ) a b =
    eval (three (state d k (.ex A) Γ) a b) p.binder := by
  unfold Traversal.Rules.result rules
  dsimp only
  rw [evalThree,route3 (tEq (state d k (.ex A) Γ) a b)]
end Parts
end TimeTravelZF.Arithmetic.Certificate.Descend