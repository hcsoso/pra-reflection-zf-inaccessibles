import TimeTravelZF.CertificateOpenPlan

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

structure Rules where
  degree : Program 1
  left : Program 1
  right : Program 1
  merge : Program 3

def visit (s k : Nat) := node 0 (node s k)
def done (v k : Nat) := node 1 (node v k)
def save (s k : Nat) := node (node s 0) k
def hold (s v k : Nat) := node (node s (v+1)) k
def push (s k : Term n) := cons .zero (cons s k)
def pop (v k : Term n) := cons .one (cons v k)
def choose (i x y : Term n) := Term.ternary .ifZero i x y

theorem zero (ρ : Fin n → Nat) : eval ρ .zero = 0 := rfl
theorem one (ρ : Fin n → Nat) : eval ρ .one = 1 := rfl
theorem succValue (ρ : Fin n → Nat) (x : Term n) :
    eval ρ (.unary .succ x) = eval ρ x + 1 := rfl
theorem pushEval (ρ : Fin n → Nat) (s k : Term n) :
    eval ρ (push s k) = visit (eval ρ s) (eval ρ k) := by rw [push,consEval,zero,consEval]; rfl
theorem popEval (ρ : Fin n → Nat) (v k : Term n) :
    eval ρ (pop v k) = done (eval ρ v) (eval ρ k) := by rw [pop,consEval,one,consEval]; rfl
theorem select (ρ : Fin n → Nat) (x y z : Term n) :
    eval ρ (choose x y z) = if eval ρ x = 0 then eval ρ y else eval ρ z := by
  rw [choose,ternaryEval,eval_ifZero]

theorem single (u : Nat) : eval (Fin.cases u Fin.elim0) (.var (n := 1) 0) = u := rfl
theorem nonzero (u w : Nat) : node u w ≠ 0 := node_ne_nil u w

namespace Rules
variable (f : Rules)
def result (s a b : Nat) := f.merge.eval (three s a b)
def instruction (s a b : Term n) := Term.ternary f.merge s a b
def start (s k : Term n) :=
  choose (.unary f.degree s)
    (pop (f.instruction s .zero .zero) k)
    (push (.unary f.left s) (cons (cons s .zero) k))
def resume (v k : Term n) :=
  let s := first (first k)
  let a := rest (first k)
  let z := rest k
  choose k (pop v .zero)
    (choose a
      (choose (.unary .pred (.unary f.degree s))
        (pop (f.instruction s v .zero) z)
        (push (.unary f.right s) (cons (cons s (.unary .succ v)) z)))
      (pop (f.instruction s (.unary .pred a) v) z))

def tick (x : Term n) :=
  let a := first (rest x)
  let k := rest (rest x)
  choose (first x) (f.start a k) (f.resume a k)
def step := Test.term (f.tick (.var (n := 1) 0))

theorem visitEq (s k : Nat) :
    call f.step (visit s k) =
      if call f.degree s = 0 then done (f.result s 0 0) k
      else visit (call f.left s) (save s k) := by
  rw [step,TupleCode.callEq]

  simp only [tick,select,firstEval,restEval,single,visit,fstNode,sndNode,↓reduceIte,start,
    unaryEval,pushEval,popEval,consEval,zero,instruction,ternaryEval,save,result]

theorem doneEq (v k : Nat) :
    call f.step (done v k) =
      let s := fstN (fstN k)
      let a := sndN (fstN k)
      let z := sndN k
      if k = 0 then done v 0
      else if a = 0 then
        if call f.degree s - 1 = 0 then done (f.result s v 0) z
        else visit (call f.right s) (hold s v z)
      else done (f.result s (a-1) v) z := by
  rw [step,TupleCode.callEq]

  simp only [tick,select,firstEval,restEval,single,done,fstNode,sndNode,reduceCtorEq,
    ↓reduceIte,resume,unaryEval,show ∀ i, call pred i = i-1 from fun i => eval_pred i,
    show ∀ i, call succ i = i+1 from fun _ => rfl,pushEval,popEval,consEval,zero,
    instruction,ternaryEval,hold,result]

theorem afterLeft (s k v : Nat) :
    call f.step (done v (save s k)) =
      if call f.degree s - 1 = 0 then done (f.result s v 0) k
      else visit (call f.right s) (hold s v k) := by
  simp only [doneEq,save,nonzero,↓reduceIte,fstNode,sndNode]
theorem afterRight (s a v k : Nat) :
    call f.step (done v (hold s a k)) = done (f.result s a v) k := by
  simp only [doneEq,hold,nonzero,↓reduceIte,fstNode,sndNode,Nat.succ_ne_zero,Nat.add_sub_cancel]

end Rules
end TimeTravelZF.Arithmetic.Certificate.Traversal