import TimeTravelZF.CertificateSuccessor
import TimeTravelZF.ParamCourse

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Substitution
open Program Stopping Coding Indexed PRLogic Scan.MP

def scanWith (s : Program 3) :=
  (paramCourse s).apply₂ (address.apply₂ (.proj 0 : Program 3) (.proj 1)) (.proj 2)
def run (s : Program 3) (x d t : Nat) := (scanWith s).eval (three x d t)
def memory (s : Program 3) (x d t : Nat) := (paramTable s).eval (two (key x d) t)
def row (s : Program 3) (x d t : Nat) := two (key x d) (memory s x d t)
def lift (f : Program 2) := f.apply₂ (.proj 0 : Program 3) (.proj 1)

theorem runEq (s : Program 3) (x d t : Nat) :
    run s x d t = (paramCourse s).eval (two (key x d) t) := by
  rw [run,scanWith,app₂,app₂,project,project,project,first₃,second₃,last₃,
    address,addrEq,project,project,first₂,last₂]

theorem inspect (s : Program 3) (x d t : Nat) :
    run s x d t = s.eval (three (key x d) (memory s x d t) t) :=
  (runEq _ _ _ _).trans (eval_paramCourse _ _ _)

theorem liftEq (f : Program 2) (x y z : Nat) :
    (lift f).eval (three x y z) = f.eval (two x y) := rfl

variable {s : Program 3} {x d t y v : Nat} {a b : Program 2}

theorem getX : X.eval (row s x d t) = x := by
  rw [X,Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.WidthScan.sourceP,
    app₁,project,row,first₂,eval_leftCode,key,unpair_pair]
theorem getD : W.eval (row s x d t) = d := by
  have u : (rightCode.apply₁ (.proj 0)).eval (row s x d t) = x+(x+d) := by
    rw [app₁,project,row,first₂,eval_rightCode,key,unpair_pair]
  change (sub.apply₂ (sub.apply₂ (rightCode.apply₁ (.proj 0)) X) X).eval (row s x d t) = _
  rw [app₂,app₂,u,getX,eval_sub,eval_sub]
  omega

theorem child (h : a.eval (row s x d t) = y) (e : b.eval (row s x d t) = v)
    (lt : key y v < key x d) :
    (fetch a b).eval (row s x d t) = run s y v t := by
  rw [fetch,Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.WidthScan.readP,app₃,
    addrEq,h,e,project,project,row,first₂,last₂,runEq]
  exact eval_readTable_param s t lt

def raise := Program.recNat (.proj 0 : Program 1)
  (Shift.expr.apply₂ (.proj 1) (.zero 3))
def raised (d t : Nat) := raise.eval (two d t)

theorem iterateSucc (f : Program 2) (d t : Nat) :
    let it := Program.recNat (.proj 0 : Program 1) (f.apply₂ (.proj 1) (.zero 3))
    it.eval (two (d+1) t) = f.eval (two (it.eval (two d t)) 0) := rfl

theorem raisedSucc (d t : Nat) : raised (d+1) t = Shift.T (raised d t) 0 := iterateSucc Shift.expr d t

def variableP : Program 3 :=
  let i := lift Shift.raw
  let w := lift W
  ifLt i w (nodeCode.apply₂ (.zero 3) i)
    (ifLt w i (nodeCode.apply₂ (.zero 3) (pred.apply₁ i)) (raise.apply₂ w (.proj 2)))

def replaceVar (i d t : Nat) :=
  if i < d then node 0 i else if d < i then node 0 (i-1) else raised d t

theorem varEq (i d t : Nat) :
    variableP.eval (three (key (node 0 i) d) (memory s (node 0 i) d t) t) =
      replaceVar i d t := by
  have raw : (lift Shift.raw).eval (three (key (node 0 i) d) (memory s (node 0 i) d t) t) = i := by
    change (rhs X).eval (row s (node 0 i) d t) = i
    rw [rhsValue,getX,sndNode]
  have dep : (lift W).eval (three (key (node 0 i) d) (memory s (node 0 i) d t) t) = d :=
    getD (s := s) (x := node 0 i) (t := t)
  simp only [variableP,eval_ifLt,app₂,raw,dep,app₁,eval_pred,project,last₃,eval_nodeCode]
  rfl

def Fits {m n : Nat} (σ : Fin n → Term m) (d t : Nat) :=
  ∀ i, replaceVar i.val d t = term (σ i)

theorem ground {n : Nat} (u : Term n) : Fits (Fin.cases u Term.var) 0 (term u) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp [Fin.cases_succ,replaceVar,term]

theorem deeper {n m : Nat} {σ : Fin n → Term m} (ok : Fits σ d t) :
    Fits (Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)) (d+1) t := by
  intro i
  cases i using Fin.cases with
  | zero => simp [replaceVar,term]
  | succ i =>
    simp only [Fin.cases_succ,Fin.val_succ]
    rw [← Shift.zeroInsert,← Shift.mapTerm,← ok i]
    simp only [replaceVar,Nat.succ_lt_succ_iff,raisedSucc]
    split
    · rw [Shift.varValue]; simp
    · split
      next lt =>
        rw [Shift.varValue]
        have h : (i.val-1)+1 = i.val := by omega
        simp [h]
      next => rfl

end TimeTravelZF.Arithmetic.Certificate.Substitution