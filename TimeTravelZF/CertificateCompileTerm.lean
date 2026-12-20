import TimeTravelZF.CertificateGuardedPlan

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm
open Program Stopping Coding Indexed Scan.MP PRLogic
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs

def raw := rhs X
def kids := rhs raw
def symbol := lhs kids
def vectorPart := rhs kids
def variableP := nodeCode.apply₂ (constNat 2 2) raw
def appP := nodeCode.apply₂ (constNat 2 3) (nodeCode.apply₂ (lhs raw)
  (nodeCode.apply₂ symbol (rightCode.apply₁ (fetch vectorPart W))))
def termPart := ifZero.apply₃ (lhs X) variableP appP
def vectorBody := nodeCode.apply₂ (leftCode.apply₁ (fetch (lhs X) W))
  (rightCode.apply₁ (fetch raw W))
def vectorP := ifZero.apply₃ X (.zero 2) vectorBody
def step := pairCode.apply₂ termPart vectorP
def expr := leftCode.apply₁ (scan step)
def argsP := rightCode.apply₁ (scan step)
def T (x d : Nat) := expr.eval (two x d)
def U (x d : Nat) := argsP.eval (two x d)
def argsAt (x d : Nat) := env step x d

theorem runT (x w : Nat) : T x w = termPart.eval (argsAt x w) := by
  rw [T,expr,app₁,eval_leftCode]
  change (unpair (atKey step x w)).1 = _
  rw [evalScan]
  exact (congrArg (fun u => (unpair u).1)
    ((app₂ .pairCode termPart vectorP (argsAt x w)).trans (eval_pairCode _ _))).trans
      (by simp)

theorem runU (x w : Nat) : U x w = vectorP.eval (argsAt x w) := by
  rw [U,argsP,app₁,eval_rightCode]
  change (unpair (atKey step x w)).2 = _
  rw [evalScan]
  exact (congrArg (fun u => (unpair u).2)
    ((app₂ .pairCode termPart vectorP (argsAt x w)).trans (eval_pairCode _ _))).trans
      (by simp)


theorem varValue (i d : Nat) : T (node 0 i) d =
    node 2 i := by
  rw [runT,termPart,app₃,eval_ifZero,variableP,app₂,eval_nodeCode,eval_constNat,
    raw,rhsValue,lhsValue,argsAt,source,fstNode,sndNode]
  rfl

theorem appValue (m f xs d : Nat) :
    T (node 1 (node m (node f xs))) d = node 3 (node m (node f (U xs d))) := by
  let x := node 1 (node m (node f xs))
  have v : vectorPart.eval (argsAt x d) = xs := by
    simp only [vectorPart,kids,raw,rhsValue,argsAt,x,source,sndNode]
  have lt : xs < x := Nat.lt_trans (right_lt_node _ _)
    (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _))
  have r : (fetch vectorPart W).eval (argsAt x d) = atKey step xs d :=
    lookup v (width _ _ _) (fixed _ lt)
  unfold x at r
  rw [runT,termPart,app₃,eval_ifZero,appP,app₂,eval_nodeCode,app₂,eval_nodeCode,
    app₂,eval_nodeCode,app₁,r,eval_constNat]
  simp only [symbol,kids,raw,argsAt,lhsValue,rhsValue,source,sndNode,fstNode,
    Nat.succ_ne_zero,↓reduceIte]
  rfl

theorem nilValue (d : Nat) : U 0 d = 0 := by
  rw [runU,vectorP,app₃,eval_ifZero,argsAt,source]
  simp only [↓reduceIte]
  rfl

theorem consValue (a xs d : Nat) :
    U (node a xs) d = node (T a d) (U xs d) := by
  have l : (lhs X).eval (argsAt (node a xs) d) = a := by rw [lhsValue,argsAt,source,fstNode]
  have r : raw.eval (argsAt (node a xs) d) = xs := by rw [raw,rhsValue,argsAt,source,sndNode]
  have v : W.eval (argsAt (node a xs) d) = d := width _ _ _
  rw [runU,vectorP,app₃,eval_ifZero,vectorBody,app₂,eval_nodeCode,app₁,app₁]
  have e₁ : (fetch (lhs X) W).eval (argsAt (node a xs) d) = atKey step a d :=
    lookup l v (fixed _ (left_lt_node _ _))
  have e₂ : (fetch raw W).eval (argsAt (node a xs) d) = atKey step xs d :=
    lookup r v (fixed _ (right_lt_node _ _))
  rw [e₁,e₂,argsAt,source]
  simp only [show node a xs ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

theorem mapArgs {n m : Nat} (d : Nat) (xs : Fin m → Term n)
    (ih : ∀ i, T (term (xs i)) d = program (Test.term (xs i))) :
    U (Expression.terms xs) d = args (Test.pack (fun i => Test.term (xs i))) := by
  induction m with
  | zero => exact nilValue d
  | succ m recu =>
    change U (node (term (xs 0)) (Expression.terms fun i : Fin m => xs i.succ)) d = _
    rw [consValue,ih,recu _ (fun i => ih i.succ)]
    rfl

theorem mapTerm {n : Nat} (d : Nat) (t : Term n) :
    T (term t) d = program (Test.term t) := by
  induction t with
  | var i => rw [term,varValue]; rfl
  | app f xs ih =>
    rw [term,appValue]
    exact congrArg (fun x => node 3 (node _ (node (program f) x))) (mapArgs d xs ih)

def compiler := expr.apply₂ (.proj 0 : Program 1) (.zero 1)
theorem exactCode {n : Nat} (t : Term n) :
    compiler.eval (Fin.cases (term t) Fin.elim0) = program (Test.term t) :=
  mapTerm 0 t

theorem applied {n m : Nat} (ρ : Fin n → Nat) {x : Term n} {t : Term m}
    (h : Pattern.eval ρ x = term t) :
    Pattern.eval ρ (.unary compiler x) = program (Test.term t) := by
  change compiler.eval (Fin.cases (Pattern.eval ρ x) Fin.elim0) = _
  rw [h,exactCode]

end TimeTravelZF.Arithmetic.Certificate.CompileTerm