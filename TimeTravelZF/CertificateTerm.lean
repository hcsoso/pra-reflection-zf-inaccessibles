import TimeTravelZF.CertificateSymbolExact

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Expression
open Program Stopping Coding Indexed Scan.MP
open Aux.Replay.Numeric.Internal (gate)
open Symbol (ensure branch flag tail ar lengthAt listCheck flagEq ensureEq
  choose succEval zeroEval)

def application := ensure Symbol.children
  (gate (Symbol.valid.apply₂ (lhs Symbol.children) ar) (constNat 2 1)
    (flag (lengthAt (rhs Symbol.children) W) (succ.apply₁ ar)))
def classify := ensure X (branch 0 (ifLt tail W (constNat 2 1) (.zero 2))
  (branch 1 application (.zero 2)))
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


variable {x w y v : Nat} {a b : Program 2}
theorem readV (h : a.eval (argsAt x w) = y) (u : b.eval (argsAt x w) = v)
    (lt : key y v < key x w) : (Symbol.ok a b).eval (argsAt x w) = V y v := by
  rw [Symbol.ok,app₁,show (fetch a b).eval (argsAt x w) = _ from lookup h u lt,V,valid,app₁]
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
    if i = 0 then (if p < w then 1 else 0)
    else if i = 1 then application.eval (argsAt (node i p) w) else 0 := by
  have e : X.eval (argsAt (node i p) w) ≠ 0 := by rw [argsAt,source]; exact node_ne_nil _ _
  have decideTag (j : Nat) (a b : Program 2) :
      (branch j a b).eval (argsAt (node i p) w) = if i = j then
        a.eval (argsAt (node i p) w) else b.eval (argsAt (node i p) w) := by
    unfold argsAt
    rw [branch,app₃,eval_ifZero,flagEq,lhsValue,source,fstNode,eval_constNat]
    split <;> simp_all
  rw [runV,classify,ensureEq]
  simp only [e,↓reduceIte,decideTag,eval_ifLt,eval_constNat,data,widthAt,zeroEval]

theorem appValue (q f xs w : Nat) :
    V (node 1 (node q (node f xs))) w =
      if Symbol.V f q = 1 then (if C xs w = q+1 then 1 else 0) else 0 := by
  let x := node 1 (node q (node f xs))
  have k : Symbol.children.eval (argsAt x w) = node f xs := by
    unfold x
    rw [Symbol.children,rhsValue,data,sndNode]
  have a : ar.eval (argsAt x w) = q := by unfold x; rw [ar,lhsValue,data,fstNode]
  have l : (lhs Symbol.children).eval (argsAt x w) = f := by rw [lhsValue,k,fstNode]
  have r : (rhs Symbol.children).eval (argsAt x w) = xs := by rw [rhsValue,k,sndNode]
  have d : xs < x := Nat.lt_trans (right_lt_node _ _)
    (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _))
  rw [nodeV]
  change application.eval (argsAt x w) = _
  rw [application,ensureEq,Scan.gateValue,flagEq,app₂,l,
    readC r (widthAt _ _) (fixed _ d),eval_constNat,succEval,a,k]
  simp only [show node f xs ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

theorem appEmpty (p w : Nat) (h : sndN p = 0) : V (node 1 p) w = 0 := by
  rw [nodeV]
  change application.eval (argsAt (node 1 p) w) = _
  rw [application,ensureEq,Symbol.children,rhsValue,data,h]
  simp only [↓reduceIte]

open PRLogic
def terms {n m : Nat} (xs : Fin m → Term n) := vector fun i => term (xs i)

theorem vectorOK {n m : Nat} (xs : Fin m → Term n)
    (ih : ∀ i, V (term (xs i)) n = 1) : C (terms xs) n = m+1 := by
  induction m with
  | zero => exact emptyC _
  | succ m recu =>
    change C (node (term (xs 0)) (terms fun i : Fin m => xs i.succ)) n = _
    rw [consC,ih,recu _ (fun i => ih i.succ)]
    simp

theorem forward {n : Nat} (t : Term n) : V (term t) n = 1 := by
  induction t with
  | var i => rw [term,nodeV]; simp [i.isLt]
  | app f xs ih =>
    rw [term,appValue,Symbol.forward]
    simp only [← show terms xs = vector (fun i => term (xs i)) from rfl,vectorOK xs ih,↓reduceIte]

end TimeTravelZF.Arithmetic.Certificate.Expression