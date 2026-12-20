import TimeTravelZF.CertificateMenuFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MenuSaved
open Program Stopping Coding PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Transfer
open TreeScan.Travel.Inputs
open Pattern (eval consEval numeralEval)
open TupleCode (loop enter run call binaryEval callEq)
open GroupCode (operation opEq)
open Script.Scan (tl)
open Specialize (lhs rhs strip rowAt valueAt)

variable {n : Nat}

def single (f : Term 4 → Term 4) : Program 1 :=
  Test.term (operation (fun t _ _ _ => f t) (.var 0) (.var 0) (.var 0) (.var 0))

theorem singleEq (f : Term 4 → Term 4) (x y : Term 2)
    (h : (f (.var 0)).subst (RootCut.four x x x x) = y) :
    call (single f) (term x) = term y := by
  rw [single,callEq]
  have e : eval (Fin.cases (term x) Fin.elim0 : Fin 1 → Nat) (.var 0) = term x := rfl
  exact opEq e e e e h

theorem stripEq (l : Nat) (x : Term 2) :
    loop (single tl) l (term x) = term (strip l x) := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    have h : call (single tl) (term x) = term (tl x) := singleEq tl x _ (by simp only [tl,Term.subst_unary,Term.subst]; rfl)
    rw [enter,h,ih,strip]

def project := single (fun x => valueAt (lhs x))
def readRow := project.apply₁ (run (single rhs))

theorem rowEq (l : Nat) (x : Term 2) :
    call project (loop (single rhs) l (term x)) = term (valueAt (rowAt l x)) := by
  induction l generalizing x with
  | zero =>
    refine singleEq (fun t => valueAt (lhs t)) x _ ?_
    simp only [rowAt,valueAt,lhs,tl,Term.subst_binary,Term.subst_zero,Term.subst_unary,Term.subst]
    rfl
  | succ l ih =>
    have h : call (single rhs) (term x) = term (rhs x) := singleEq rhs x _ (by simp only [rhs,tl,Term.subst_unary,Term.subst]; rfl)
    rw [enter,h,ih,rowAt]

theorem readEq (l : Nat) (x : Term 2) :
    readRow.eval (two l (term x)) = term (valueAt (rowAt l x)) := by
  rw [readRow,app₁]
  exact rowEq l x

def rows (x : Term 2) (k : Nat) :=
  (List.range k).map fun j => valueAt (rowAt (k-1-j) x)

theorem grow (x : Term 2) (k : Nat) :
    rows x (k+1) = valueAt (rowAt k x) :: rows x k := by
  apply List.ext_getElem
  · simp [rows]
  · intro i h h'
    cases i with
    | zero => simp [rows]
    | succ j =>
      simp only [rows,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
      rw [show k+1-1-(j+1) = k-1-j by omega]

def layer := nodeCode.apply₂ (readRow.apply₂ (.proj 0 : Program 3) (.proj 2)) (.proj 1)
def collect := Program.recNat (.zero 1) layer

theorem next (s : Program 3) (k x : Nat) :
    (Program.recNat (.zero 1) s).eval (two (k+1) x) =
      s.eval (three k ((Program.recNat (.zero 1) s).eval (two k x)) x) := rfl

theorem layerEq (k y : Nat) (x : Term 2) :
    layer.eval (three k y (term x)) = node (term (valueAt (rowAt k x))) y := by
  rw [layer,app₂,eval_nodeCode,app₂,Program.project,Program.project,Program.project,
    first₃,last₃,second₃,readEq]

theorem collectEq (k : Nat) (x : Term 2) :
    collect.eval (two k (term x)) = listCode term (rows x k) := by
  unfold collect
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [next,layerEq,ih,grow,listCode_cons]

def start (x : Term 2) := Term.unary .leftCode (TreeScan.argument x)
def root (u j : Term n) (x : Term 2) :=
  Term.binary (run (single tl)) (.unary .succ u)
    (.binary (run (single tl)) j (.numeral (term (start x))))
def saved (u j : Term n) (x : Term 2) :=
  Term.binary collect (.binary .sub u (.unary .succ j)) (root u j x)

variable {ρ : Fin n → Nat} {u j : Term n} {m l : Nat}

theorem rootEq (hu : eval ρ u = m) (hj : eval ρ j = l) (x : Term 2) :
    eval ρ (root u j x) = term (Specialize.root m l x) := by
  have e : eval ρ (.unary .succ u) = m+1 := congrArg Nat.succ hu
  rw [root,binaryEval,binaryEval,e,hj,numeralEval]
  change loop (single tl) (m+1) (loop (single tl) l (term (start x))) = _
  rw [stripEq,stripEq]
  rfl

theorem savedEq (hu : eval ρ u = m) (hj : eval ρ j = l) (x : Term 2) :
    eval ρ (saved u j x) = listCode term (Specialize.saved m l x) := by
  have e : eval ρ (.unary .succ j) = l+1 := congrArg Nat.succ hj
  rw [saved,binaryEval,binaryEval,hu,e,eval_sub,rootEq hu hj,collectEq,rows,Specialize.saved,
    Nat.add_comm l 1]
  apply congrArg (listCode term)
  apply List.map_congr_left
  intro i _
  rw [show m-(1+l)-1-i = m-1-(1+l+i) by omega]

end TimeTravelZF.Arithmetic.Certificate.MenuSaved
