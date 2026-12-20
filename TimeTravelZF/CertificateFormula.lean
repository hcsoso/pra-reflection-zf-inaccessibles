import TimeTravelZF.CertificateTermExact

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Sentence
open Program Stopping Coding Indexed Scan.MP PRLogic
open Aux.Replay.Numeric.Internal (gate)
open Symbol (ensure branch flag tail flagEq ensureEq succEval zeroEval)

def binary (u v : Program 2) := ensure tail
  (gate u (constNat 2 1) (flag v (constNat 2 1)))
def equality := binary (Expression.valid.apply₂ (lhs tail) W)
  (Expression.valid.apply₂ (rhs tail) W)
def connective := binary (fetch (lhs tail) W) (fetch (rhs tail) W)
def quantifier := fetch tail (succ.apply₁ W)
def step := ensure X (branch 0 (flag tail (.zero 2))
  (branch 1 equality (branch 2 connective (branch 3 connective
    (branch 4 quantifier (branch 5 quantifier (.zero 2)))))))
def valid := scan step
def V (x w : Nat) := valid.eval (two x w)
def argsAt (x w : Nat) := env step x w

theorem data (i p w : Nat) : tail.eval (argsAt (node i p) w) = p := by
  rw [argsAt,tail,rhsValue,source,sndNode]
theorem widthAt (x w : Nat) : W.eval (argsAt x w) = w := width _ _ _

theorem zero (w : Nat) : V 0 w = 0 := by
  change atKey step 0 w = _
  rw [evalScan]
  change (ensure X _).eval (env step 0 w) = _
  rw [ensureEq,source]
  simp only [↓reduceIte]

theorem chooseTag (i p w j : Nat) (a b : Program 2) :
    (branch j a b).eval (argsAt (node i p) w) = if i = j then
      a.eval (argsAt (node i p) w) else b.eval (argsAt (node i p) w) := by
  unfold argsAt
  rw [branch,app₃,eval_ifZero,flagEq,lhsValue,source,fstNode,eval_constNat]
  split <;> simp_all

theorem bindEq (i p w : Nat) :
    quantifier.eval (argsAt (node i p) w) = V p (w+1) :=
  lookup (data i p w) ((succEval _ _).trans (congrArg Nat.succ (widthAt _ _)))
    (deeper _ (right_lt_node _ _))

theorem nodeV (i p w : Nat) : V (node i p) w =
    if i = 0 then (if p = 0 then 1 else 0)
    else if i = 1 then equality.eval (argsAt (node i p) w)
    else if i = 2 then connective.eval (argsAt (node i p) w)
    else if i = 3 then connective.eval (argsAt (node i p) w)
    else if i = 4 then V p (w+1)
    else if i = 5 then V p (w+1) else 0 := by
  have e : X.eval (argsAt (node i p) w) ≠ 0 := by rw [argsAt,source]; exact node_ne_nil _ _
  change atKey step (node i p) w = _
  rw [evalScan]
  change (ensure X _).eval (argsAt (node i p) w) = _
  rw [ensureEq]
  simp only [e,↓reduceIte,chooseTag,flagEq,data,bindEq,zeroEval]

theorem binaryValue (i p w : Nat) (u v : Program 2) :
    (binary u v).eval (argsAt (node i p) w) =
      if p = 0 then 0 else if u.eval (argsAt (node i p) w) = 1 then
        (if v.eval (argsAt (node i p) w) = 1 then 1 else 0) else 0 := by
  rw [binary,ensureEq,data,Scan.gateValue,flagEq,eval_constNat]

theorem atomValue (i a b w : Nat) :
    equality.eval (argsAt (node i (node a b)) w) =
      if Expression.V a w = 1 then (if Expression.V b w = 1 then 1 else 0) else 0 := by
  rw [equality,binaryValue,app₂,app₂,lhsValue,rhsValue,data,widthAt,fstNode,sndNode]
  simp only [show node a b ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

theorem connValue (i a b w : Nat) :
    connective.eval (argsAt (node i (node a b)) w) =
      if V a w = 1 then (if V b w = 1 then 1 else 0) else 0 := by
  let x := node i (node a b)
  have l : (lhs tail).eval (argsAt x w) = a := by unfold x; rw [lhsValue,data,fstNode]
  have r : (rhs tail).eval (argsAt x w) = b := by unfold x; rw [rhsValue,data,sndNode]
  have u : a < x := Nat.lt_trans (left_lt_node _ _) (right_lt_node _ _)
  have v : b < x := Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)
  have left : (fetch (lhs tail) W).eval (argsAt x w) = V a w :=
    lookup l (widthAt _ _) (fixed _ u)
  have right : (fetch (rhs tail) W).eval (argsAt x w) = V b w :=
    lookup r (widthAt _ _) (fixed _ v)
  unfold x at left right
  rw [connective,binaryValue,left,right]
  simp only [show node a b ≠ 0 from node_ne_nil _ _,↓reduceIte]

theorem forward {n : Nat} (A : Formula n) : V (formula A) n = 1 := by
  induction A with
  | falsum => rw [formula,nodeV]; rfl
  | eq a b =>
    rw [formula,nodeV,atomValue,Expression.forward,Expression.forward]; rfl
  | imp A B i j | conj A B i j =>
    rw [formula,nodeV,connValue,i,j]; rfl
  | all _ i | ex _ i =>
    rw [formula,nodeV,i]; rfl

end TimeTravelZF.Arithmetic.Certificate.Sentence