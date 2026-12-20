import TimeTravelZF.CertificateReplace
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base.Equations
open PRLogic Program Stopping Coding Scan.MP PRA
variable {n m k : Nat}

def applyCode (w f xs : Nat) := node 1 (node w (node f xs))
def applyP (w f xs : Program k) := nodeCode.apply₂ (constNat k 1)
  (nodeCode.apply₂ w (nodeCode.apply₂ f xs))

theorem applyValue (w f xs : Program k) (r : Fin k → Nat) :
    (applyP w f xs).eval r = applyCode (w.eval r) (f.eval r) (xs.eval r) := by
  simp only [applyP,app₂,eval_nodeCode,eval_constNat,applyCode]

theorem termApp (f : Program m) (xs : Fin m → Term n) :
    term (.app f xs) = applyCode m (program f) (Expression.terms xs) := rfl

theorem vectorCons (x : Term n) (xs : Fin m → Term n) :
    Expression.terms (Fin.cases x xs) = node (term x) (Expression.terms xs) := rfl

theorem vectorRead (xs : Fin m → Term n) (i : Fin m) :
    pick i.val (Expression.terms xs) = term (xs i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change pick i.val (node (term (xs 0)) (Expression.terms fun j : Fin m => xs j.succ)) = _
    cases i using Fin.cases with
    | zero => exact (pickZero _).trans (fstNode _ _)
    | succ j => rw [Fin.val_succ,pickTail,sndNode]; exact ih _ _

def rowStep : Program 3 :=
  let x : Program 3 := .proj 0
  let a : Program 3 := .proj 2
  let next := readTable.apply₃ x (.proj 1) (rhs x)
  ifZero.apply₃ x (.zero 3)
    (nodeCode.apply₂ (applyP (lhs a) (lhs x) (rhs a)) next)
def rows := paramCourse rowStep
def mapped (w xs gs : Nat) := rows.eval (two gs (node w xs))

theorem empty (w xs : Nat) : mapped w xs 0 = 0 := by
  rw [mapped,rows,eval_paramCourse]
  change (ifZero.apply₃ (.proj 0) (.zero 3) _).eval (three 0 _ _) = _
  rw [app₃,eval_ifZero,project,first₃]
  simp only [↓reduceIte]
  rfl

theorem cons (w xs f fs : Nat) :
    mapped w xs (node f fs) = node (applyCode w f xs) (mapped w xs fs) := by
  rw [mapped,rows,eval_paramCourse]
  change (ifZero.apply₃ (.proj 0) (.zero 3) (nodeCode.apply₂ (applyP _ _ _)
      (readTable.apply₃ _ _ _))).eval (three (node f fs) _ (node w xs)) = _
  simp only [app₃,app₂,eval_nodeCode,applyValue,eval_ifZero,lhsValue,rhsValue,
    project,first₃,second₃,last₃,fstNode,sndNode,show node f fs ≠ 0 from node_ne_nil _ _,
    ↓reduceIte,eval_readTable_param _ _ (right_lt_node f fs)]
  rfl

theorem mapTerms (gs : Arguments m k) (xs : Fin m → Term n) :
    mapped m (Expression.terms xs) (args gs) = Expression.terms (argumentTerms xs gs) := by
  induction k with
  | zero => cases gs; exact empty _ _
  | succ k ih =>
    cases gs with
    | cons f fs => rw [args,cons,ih,argumentTerms,vectorCons,termApp]

end TimeTravelZF.Arithmetic.Certificate.Base.Equations