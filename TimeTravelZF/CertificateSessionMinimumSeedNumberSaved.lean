import TimeTravelZF.CertificateMenuSaved

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberSaved
open Program Stopping Coding PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Transfer
open TreeScan.Travel.Inputs
open Pattern (eval consEval numeralEval)
open TupleCode (loop enter run call binaryEval callEq)
open GroupCode (operation opEq)
open Script.Scan (tl)
open Specialize (lhs rhs strip rowAt valueAt)

variable {n r : Nat}
open MenuSaved (single project readRow layer collect next)

theorem singleEq (f : Term 4 → Term 4) (x y : Term r)
    (h : (f (.var 0)).subst (RootCut.four x x x x) = y) :
    call (single f) (term x) = term y := by
  rw [MenuSaved.single,callEq]
  have e : eval (Fin.cases (term x) Fin.elim0 : Fin 1 → Nat) (.var 0) = term x := rfl
  exact opEq e e e e h

theorem stripEq (l : Nat) (x : Term r) :
    loop (single tl) l (term x) = term (strip l x) := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    have h : call (single tl) (term x) = term (tl x) := singleEq tl x _ (by simp only [tl,Term.subst_unary,Term.subst]; rfl)
    rw [enter,h,ih,strip]

theorem rowEq (l : Nat) (x : Term r) :
    call project (loop (single rhs) l (term x)) = term (valueAt (rowAt l x)) := by
  induction l generalizing x with
  | zero =>
    refine singleEq (fun t => valueAt (lhs t)) x _ ?_
    simp only [rowAt,valueAt,lhs,tl,Term.subst_binary,Term.subst_zero,Term.subst_unary,Term.subst]
    rfl
  | succ l ih =>
    have h : call (single rhs) (term x) = term (rhs x) := singleEq rhs x _ (by simp only [rhs,tl,Term.subst_unary,Term.subst]; rfl)
    rw [enter,h,ih,rowAt]

theorem readEq (l : Nat) (x : Term r) :
    readRow.eval (two l (term x)) = term (valueAt (rowAt l x)) := by
  rw [readRow,app₁]
  exact rowEq l x

def rows (x : Term r) (k : Nat) :=
  (List.range k).map fun j => valueAt (rowAt (k-1-j) x)

theorem grow (x : Term r) (k : Nat) :
    rows x (k+1) = valueAt (rowAt k x) :: rows x k := by
  apply List.ext_getElem
  · simp [rows]
  · intro i h h'
    cases i with
    | zero => simp [rows]
    | succ j =>
      simp only [rows,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
      rw [show k+1-1-(j+1) = k-1-j by omega]

theorem layerEq (k y : Nat) (x : Term r) :
    layer.eval (three k y (term x)) = node (term (valueAt (rowAt k x))) y := by
  rw [layer,app₂,eval_nodeCode,app₂,Program.project,Program.project,Program.project,
    first₃,last₃,second₃,readEq]

theorem collectEq (k : Nat) (x : Term r) :
    collect.eval (two k (term x)) = listCode term (rows x k) := by
  unfold collect
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [MenuSaved.next,layerEq,ih,grow,listCode_cons]

def start (x : Term r) := Term.unary .leftCode (TreeScan.argument x)
def root (u j : Term n) (x : Term r) :=
  Term.binary (run (single tl)) (.unary .succ u)
    (.binary (run (single tl)) j (.numeral (term (start x))))
def saved (u j : Term n) (x : Term r) :=
  Term.binary collect (.binary .sub u (.unary .succ j)) (root u j x)

variable {ρ : Fin n → Nat} {u j : Term n} {m l : Nat}

theorem rootEq (hu : eval ρ u = m) (hj : eval ρ j = l) (x : Term r) :
    eval ρ (root u j x) = term (Specialize.root m l x) := by
  have e : eval ρ (.unary .succ u) = m+1 := congrArg Nat.succ hu
  rw [root,binaryEval,binaryEval,e,hj,numeralEval]
  change loop (single tl) (m+1) (loop (single tl) l (term (start x))) = _
  rw [stripEq,stripEq]
  rfl

theorem savedEq (hu : eval ρ u = m) (hj : eval ρ j = l) (x : Term r) :
    eval ρ (saved u j x) = listCode term (Specialize.saved m l x) := by
  have e : eval ρ (.unary .succ j) = l+1 := congrArg Nat.succ hj
  rw [saved,binaryEval,binaryEval,hu,e,eval_sub,rootEq hu hj,collectEq,rows,Specialize.saved,
    Nat.add_comm l 1]
  apply congrArg (listCode term)
  apply List.map_congr_left
  intro i _
  rw [show m-(1+l)-1-i = m-1-(1+l+i) by omega]

open MenuFormula (compose recover)
open Aux
theorem formulaEq {ρ : Fin r → Nat} {b t g : Term r} {B : F} {d : Nat}
    {xs : List (Term n)} (fit : B.num ≤ xs.length + d)
    (hb : eval ρ b = formulaCode B) (ht : eval ρ t = d)
    (hg : eval ρ g = listCode term xs) :
    eval ρ (compose b t g) = term (Specialize.formula xs d B) := by
  have h : B.num ≤ (Reflection.variables xs.length).length + d := by
    simpa [Reflection.variables] using fit
  have hz : eval ρ .zero = 0 := rfl
  rw [compose,TupleCode.binaryEval,ChainCode.translateEq (InstanceCode.full xs.length) h hz hb ht,
    consEval,numeralEval,hg,show term (.zero : Term 2) = term (.zero : Term n) by rfl,← listCode_cons]
  refine (MenuSub.applyListEq (Term.zero :: xs)
    (Specialize.formula (Reflection.variables xs.length) d B)).trans ?_
  rw [Specialize.formulaSubst,MenuFormula.recover]


end TimeTravelZF.Arithmetic.Certificate.NumberSaved


