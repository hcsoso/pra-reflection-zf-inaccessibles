import TimeTravelZF.CertificateSymbol

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Symbol
open Program Stopping Coding Indexed Scan.MP

theorem compValue (q f xs w : Nat) :
    V (node 3 (node q (node f xs))) w =
      if V f q = 1 then (if C xs w = q+1 then 1 else 0) else 0 := by
  let x := node 3 (node q (node f xs))
  have k : children.eval (argsAt x w) = node f xs := by
    unfold x
    rw [children,rhsValue,data,sndNode]
  have a : ar.eval (argsAt x w) = q := by unfold x; rw [ar,lhsValue,data,fstNode]
  have l : (lhs children).eval (argsAt x w) = f := by rw [lhsValue,k,fstNode]
  have r : (rhs children).eval (argsAt x w) = xs := by rw [rhsValue,k,sndNode]
  have b : f+q < x := by
    have := both q (node f xs)
    have := left_lt_node f xs
    have := right_lt_node 3 (node q (node f xs))
    unfold x
    omega
  have d : xs < x := Nat.lt_trans (right_lt_node _ _)
    (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _))
  rw [nodeV]
  change compCheck.eval (argsAt x w) = _
  rw [compCheck,ensureEq,Scan.gateValue,flagEq,readV l a (inside w b),
    readC r (widthAt _ _) (fixed _ d),eval_constNat,succEval,a,k]
  simp only [show node f xs ≠ 0 from node_ne_nil _ _,↓reduceIte]

theorem compEmpty (p w : Nat) (h : sndN p = 0) : V (node 3 p) w = 0 := by
  rw [nodeV]
  change compCheck.eval (argsAt (node 3 p) w) = _
  rw [compCheck,ensureEq,children,rhsValue,data,h]
  simp only [↓reduceIte]

theorem recZero (p : Nat) : V (node 4 p) 0 = 0 := by
  rw [nodeV]
  change recCheck.eval (argsAt (node 4 p) 0) = _
  rw [recCheck,ensureEq,widthAt]
  simp only [↓reduceIte]

theorem recEmpty (w : Nat) : V (node 4 0) w = 0 := by
  rw [nodeV]
  change recCheck.eval (argsAt (node 4 0) w) = _
  rw [recCheck,ensureEq,ensureEq,data]
  simp

theorem recValue (f g w : Nat) : V (node 4 (node f g)) (w+1) =
    if V f w = 1 then (if V g (w+2) = 1 then 1 else 0) else 0 := by
  let x := node 4 (node f g)
  have l : (lhs tail).eval (argsAt x (w+1)) = f := by unfold x; rw [lhsValue,data,fstNode]
  have r : (rhs tail).eval (argsAt x (w+1)) = g := by unfold x; rw [rhsValue,data,sndNode]
  have v : (pred.apply₁ W).eval (argsAt x (w+1)) = w := by rw [app₁,eval_pred,widthAt]; rfl
  have u : (succ.apply₁ W).eval (argsAt x (w+1)) = w+2 := by rw [succEval,widthAt]
  have b : f < x := Nat.lt_trans (left_lt_node _ _) (right_lt_node _ _)
  have d : g < x := Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)
  rw [nodeV]
  change recCheck.eval (argsAt x (w+1)) = _
  rw [recCheck,ensureEq,ensureEq,Scan.gateValue,flagEq,
    readV l v (smaller b (by omega)),readV r u (deeper _ d),widthAt,eval_constNat]
  unfold x
  rw [data]
  simp only [Nat.succ_ne_zero,show node f g ≠ 0 from node_ne_nil _ _,↓reduceIte]

theorem forward (n : Nat) (f : Program n) : V (program f) n = 1 := by
  induction f using Program.rec
    (motive_2 := fun n m xs => C (args xs) n = m+1) with
  | zero => rw [program,nodeV]; rfl
  | succ => rw [program,nodeV]; rfl
  | proj i => rw [program,nodeV]; simp [i.isLt]
  | comp f xs ih ix => rw [program,compValue,ih,ix]; simp
  | recNat f g ih ig => rw [program,recValue,ih,ig]; rfl
  | nil => rw [args,emptyC]
  | cons f fs ih ix => rw [args,consC,ih,ix]; simp

theorem forwardArgs {n m : Nat} (xs : Arguments n m) : C (args xs) n = m+1 := by
  induction m with
  | zero => cases xs; rw [args,emptyC]
  | succ m ih =>
    cases xs with
    | cons f fs => rw [args,consC,forward,ih]; simp

end TimeTravelZF.Arithmetic.Certificate.Symbol