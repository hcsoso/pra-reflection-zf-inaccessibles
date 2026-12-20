import TimeTravelZF.CertificateScannerBook

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MenuSub
open Program Stopping Coding Indexed PRLogic Scan.MP

open Substitution (lift scanWith run row inspect memory liftEq getX getD child)
open Aux.Replay.Numeric (getDefault eval_getDefault)

def variableP : Program 3 := getDefault.apply₂ (.proj 2) (lift (rhs X))

def part := ifZero.apply₃ (lift (lhs X)) variableP (lift Shift.appP)
def step := pairCode.apply₂ part (lift Shift.vectorP)
def expr := leftCode.apply₁ (scanWith step)
def T (x d t : Nat) := expr.eval (three x d t)
def U (x d t : Nat) := (unpair (run step x d t)).2
def argsAt (x d t : Nat) := row step x d t

theorem runT (x d t : Nat) :
    T x d t = part.eval (three (key x d) (memory step x d t) t) := by
  rw [T,expr,app₁,eval_leftCode]
  change (unpair (run step x d t)).1 = _
  rw [inspect]
  generalize (three (key x d) (memory step x d t) t) = r
  change (unpair ((pairCode.apply₂ part (lift Shift.vectorP)).eval r)).1 = _
  rw [app₂,eval_pairCode,unpair_pair]

theorem runU (x d t : Nat) : U x d t = Shift.vectorP.eval (argsAt x d t) := by
  rw [U,inspect]
  let ρ := three (key x d) (memory step x d t) t
  change (unpair ((pairCode.apply₂ part (lift Shift.vectorP)).eval ρ)).2 = _
  rw [app₂,eval_pairCode,unpair_pair]
  rfl

theorem tag (i p d t : Nat) :
    (lift (lhs X)).eval (three (key (node i p) d) (memory step (node i p) d t) t) = i := by
  change (lhs X).eval (row step (node i p) d t) = i
  rw [lhsValue,getX,fstNode]

theorem varValue (i d t : Nat) : T (node 0 i) d t = getDefault.eval (two t i) := by
  rw [runT,part,app₃,eval_ifZero,tag,ite_eq_left rfl,variableP,app₂,project,last₃,liftEq]
  change getDefault.eval (two t ((rhs X).eval (row step (node 0 i) d t))) = _
  rw [rhsValue,getX,sndNode]

open Shift (vectorPart kids raw symbol)
theorem appValue (m f xs d t : Nat) :
    T (node 1 (node m (node f xs))) d t = node 1 (node m (node f (U xs d t))) := by
  let x := node 1 (node m (node f xs))
  have v : vectorPart.eval (argsAt x d t) = xs := by
    simp only [vectorPart,kids,raw,rhsValue,argsAt,x,getX,sndNode]
  have lt : xs < x := Nat.lt_trans (right_lt_node _ _)
    (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _))
  have r : (fetch vectorPart W).eval (argsAt x d t) = run step xs d t :=
    child v getD (fixed _ lt)
  rw [runT,part,app₃,eval_ifZero,tag]
  change Shift.appP.eval (argsAt x d t) = _
  rw [Shift.appP,app₂,eval_nodeCode,app₂,eval_nodeCode,app₂,eval_nodeCode,app₁,r,
    eval_rightCode,eval_constNat]
  simp only [symbol,kids,raw,argsAt,x,lhsValue,rhsValue,getX,sndNode,fstNode,U]

theorem nilValue (d t : Nat) : U 0 d t = 0 := by
  rw [runU,Shift.vectorP,app₃,eval_ifZero,argsAt,getX]
  simp only [↓reduceIte]
  rfl

theorem consValue (a xs d t : Nat) :
    U (node a xs) d t = node (T a d t) (U xs d t) := by
  have l : (lhs X).eval (argsAt (node a xs) d t) = a := by rw [lhsValue,argsAt,getX,fstNode]
  have r : raw.eval (argsAt (node a xs) d t) = xs := by rw [raw,rhsValue,argsAt,getX,sndNode]
  have e₁ : (fetch (lhs X) W).eval (argsAt (node a xs) d t) = run step a d t :=
    child l getD (fixed _ (left_lt_node _ _))
  have e₂ : (fetch raw W).eval (argsAt (node a xs) d t) = run step xs d t :=
    child r getD (fixed _ (right_lt_node _ _))
  rw [runU,Shift.vectorP,app₃,eval_ifZero,Shift.vectorBody,app₂,eval_nodeCode,app₁,app₁,
    e₁,e₂,argsAt,getX,eval_rightCode]
  simp only [show node a xs ≠ 0 from node_ne_nil _ _,↓reduceIte]
  rfl

variable {n m d t : Nat} {σ : Fin n → Term m}

theorem mapArgs {k : Nat} (xs : Fin k → Term n)
    (ih : ∀ i, T (term (xs i)) d t = term ((xs i).subst σ)) :
    U (Expression.terms xs) d t = Expression.terms (fun i => (xs i).subst σ) := by
  induction k with
  | zero => exact nilValue d t
  | succ k recu =>
    change U (node (term (xs 0)) (Expression.terms fun i : Fin k => xs i.succ)) d t = _
    rw [consValue,ih,recu _ (fun i => ih i.succ)]
    rfl

theorem mapTerm (ok : ∀ i : Fin n, getDefault.eval (two t i.val) = term (σ i)) (x : Term n) :
    T (term x) d t = term (x.subst σ) := by
  induction x with
  | var i => rw [term,varValue]; exact ok i
  | app f xs ih =>
    rw [term,appValue]
    exact congrArg (fun y => node 1 (node _ (node (program f) y))) (mapArgs xs ih)

def applyList : Program 2 := expr.apply₃ (.proj 0) (.zero 2) (.proj 1)

theorem lookup (ys : List (Term m)) (i : Fin ys.length) :
    getDefault.eval (two (listCode term ys) i.val) = term (ys.get i) := by
  have h : listCode term ys = listCode id (ys.map term) := by
    clear i
    induction ys with
    | nil => rfl
    | cons x l ih => rw [List.map_cons,listCode_cons,listCode_cons,ih]; rfl
  rw [h,eval_getDefault,List.getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem applyListEq (ys : List (Term m)) (u : Term ys.length) :
    applyList.eval (two (term u) (listCode term ys)) = term (u.subst ys.get) := by
  rw [applyList,app₃,project,project,first₂,last₂]
  exact mapTerm (d := 0) (lookup ys) u

end TimeTravelZF.Arithmetic.Certificate.MenuSub