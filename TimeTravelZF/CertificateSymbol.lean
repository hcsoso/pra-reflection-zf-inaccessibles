import TimeTravelZF.CertificateIndexed

/-! Simultaneously classify a number as a program and as a vector of
programs. Valid vectors carry their length plus one, including the empty
vector. Composition may change arity. Recursion checks both component
arities, so the zero-width case must be rejected. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Symbol
open Program Stopping Coding Indexed Scan.MP
open Aux.Replay.Numeric.Internal (gate)

def flag (a b : Program 2) := gate a b (constNat 2 1)
def ensure (t f : Program 2) := ifZero.apply₃ t (.zero 2) f
def branch (j : Nat) (f g : Program 2) := ifZero.apply₃ (flag (lhs X) (constNat 2 j)) g f
def ok (a b : Program 2) := leftCode.apply₁ (fetch a b)
def lengthAt (a b : Program 2) := rightCode.apply₁ (fetch a b)
def tail := rhs X
def ar := lhs tail
def children := rhs tail
def compCheck := ensure children
  (gate (ok (lhs children) ar) (constNat 2 1)
    (flag (lengthAt (rhs children) W) (succ.apply₁ ar)))
def recCheck := ensure W (ensure tail
  (gate (ok (lhs tail) (pred.apply₁ W)) (constNat 2 1)
    (flag (ok (rhs tail) (succ.apply₁ W)) (constNat 2 1))))
def classify := ensure X (branch 0 (flag tail (.zero 2))
  (branch 1 (gate tail (.zero 2) (flag W (constNat 2 1)))
    (branch 2 (ifLt tail W (constNat 2 1) (.zero 2))
      (branch 3 compCheck (branch 4 recCheck (.zero 2))))))
def listCheck := ifZero.apply₃ X (constNat 2 1)
  (gate (ok (lhs X) W) (constNat 2 1)
    (ensure (lengthAt tail W) (succ.apply₁ (lengthAt tail W))))
def step := pairCode.apply₂ classify listCheck
def valid := leftCode.apply₁ (scan step)
def count := rightCode.apply₁ (scan step)
def V (x w : Nat) := valid.eval (two x w)
def C (x w : Nat) := count.eval (two x w)
def argsAt (x w : Nat) := env step x w

theorem runV (x w : Nat) : V x w = classify.eval (argsAt x w) := by
  rw [V,valid,app₁,eval_leftCode]
  change (unpair (atKey step x w)).1 = _
  rw [evalScan]
  exact (congrArg (fun u => (unpair u).1)
    ((app₂ .pairCode classify listCheck (argsAt x w)).trans (eval_pairCode _ _))).trans
      (by simp)

theorem runC (x w : Nat) : C x w = listCheck.eval (argsAt x w) := by
  rw [C,count,app₁,eval_rightCode]
  change (unpair (atKey step x w)).2 = _
  rw [evalScan]
  exact (congrArg (fun u => (unpair u).2)
    ((app₂ .pairCode classify listCheck (argsAt x w)).trans (eval_pairCode _ _))).trans
      (by simp)

theorem flagEq (a b : Program 2) (ρ : Fin 2 → Nat) :
    (flag a b).eval ρ = if a.eval ρ = b.eval ρ then 1 else 0 := by
  rw [flag,Scan.gateValue,eval_constNat]
theorem ensureEq (a b : Program 2) (ρ : Fin 2 → Nat) :
    (ensure a b).eval ρ = if a.eval ρ = 0 then 0 else b.eval ρ := by
  rw [ensure,app₃,eval_ifZero]; rfl
theorem choose (i j p w : Nat) (a b : Program 2) :
    (branch j a b).eval (argsAt (node i p) w) = if i = j then
      a.eval (argsAt (node i p) w) else b.eval (argsAt (node i p) w) := by
  unfold argsAt
  rw [branch,app₃,eval_ifZero,flagEq,lhsValue,source,fstNode,eval_constNat]
  split <;> simp_all

variable {x w y v : Nat} {a b : Program 2}
theorem readV (h : a.eval (argsAt x w) = y) (u : b.eval (argsAt x w) = v)
    (lt : key y v < key x w) : (ok a b).eval (argsAt x w) = V y v := by
  rw [ok,app₁,show (fetch a b).eval (argsAt x w) = _ from lookup h u lt,V,valid,app₁]
  rfl
theorem readC (h : a.eval (argsAt x w) = y) (u : b.eval (argsAt x w) = v)
    (lt : key y v < key x w) : (lengthAt a b).eval (argsAt x w) = C y v := by
  rw [lengthAt,app₁,show (fetch a b).eval (argsAt x w) = _ from lookup h u lt,C,count,app₁]
  rfl

theorem tag (i p w : Nat) : (lhs X).eval (argsAt (node i p) w) = i := by
  rw [argsAt,lhsValue,source,fstNode]
theorem data (i p w : Nat) : tail.eval (argsAt (node i p) w) = p := by
  rw [argsAt,tail,rhsValue,source,sndNode]
theorem widthAt (x w : Nat) : W.eval (argsAt x w) = w := width _ _ _
theorem succEval (a : Program 2) (ρ : Fin 2 → Nat) :
    (succ.apply₁ a).eval ρ = a.eval ρ + 1 := rfl
theorem zeroEval (ρ : Fin 2 → Nat) : (Program.zero 2).eval ρ = 0 := rfl

theorem emptyV (w : Nat) : V 0 w = 0 := by
  rw [runV,classify,ensureEq,argsAt,source]
  simp only [↓reduceIte]

theorem emptyC (w : Nat) : C 0 w = 1 := by
  rw [runC,listCheck,app₃,eval_ifZero,argsAt,source,eval_constNat]
  simp only [↓reduceIte]

theorem consC (i p w : Nat) : C (node i p) w =
    if V i w = 1 then if C p w = 0 then 0 else C p w + 1 else 0 := by
  have e : X.eval (argsAt (node i p) w) ≠ 0 := by rw [argsAt,source]; exact node_ne_nil _ _
  rw [runC,listCheck,app₃,eval_ifZero,Scan.gateValue,ensureEq,succEval,
    readV (tag i p w) (widthAt _ _) (fixed w (left_lt_node _ _)),
    readC (data i p w) (widthAt _ _) (fixed w (right_lt_node _ _)),eval_constNat]
  simp only [e,↓reduceIte]

theorem nodeV (i p w : Nat) : V (node i p) w =
    if i = 0 then (if p = 0 then 1 else 0)
    else if i = 1 then (if p = 0 then (if w = 1 then 1 else 0) else 0)
    else if i = 2 then (if p < w then 1 else 0)
    else if i = 3 then compCheck.eval (argsAt (node i p) w)
    else if i = 4 then recCheck.eval (argsAt (node i p) w) else 0 := by
  have e : X.eval (argsAt (node i p) w) ≠ 0 := by rw [argsAt,source]; exact node_ne_nil _ _
  rw [runV,classify,ensureEq]
  simp only [e,↓reduceIte,choose,flagEq,Scan.gateValue,eval_ifLt,eval_constNat,
    data,widthAt,zeroEval]

end TimeTravelZF.Arithmetic.Certificate.Symbol