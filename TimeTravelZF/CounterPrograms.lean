import TimeTravelZF.CounterExistence
import TimeTravelZF.CheckCompile
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}

open TreeScan.Travel.Inputs (Test.term Test.termEq)
variable {m : Nat} {g b w q : Term n}

theorem substLit (σ : Fin m → Term n) (j : Nat) :
    (Term.numeral j).subst σ = Term.numeral j := by
  induction j with
  | zero => exact Term.subst_zero _
  | succ j ih => rw [Term.numeral, Term.subst_unary, ih]; rfl

theorem substShape (σ : Fin m → Term n) (D : ZF.Formula) (v : Rename.Slots m) :
    (shapeTerm 0 v D).subst σ = shapeTerm 0 (fun i => (v i).subst σ) D := by
  induction D generalizing v with
  | eq | mem => simp only [shapeTerm,joinCode,tagTerm,Term.subst_binary,substLit]
  | neg _ ih => simp only [shapeTerm,tagTerm,Term.subst_binary,substLit,ih]
  | conj _ _ ih jh => simp only [shapeTerm,joinCode,tagTerm,Term.subst_binary,substLit,ih,jh]
  | ex D ih =>
    have e : (fun i => (extend v i).subst σ) = extend (fun i => (v i).subst σ) := by
      funext i
      cases i with
      | zero => exact Term.subst_zero _
      | succ i => exact Term.subst_unary _ _ _
    simp only [shapeTerm,tagTerm,Term.subst_binary,substLit,ih,e]

theorem substExt (σ : Fin m → Term n) (v : Rename.Slots m) :
    (fun i => (extend v i).subst σ) = extend (fun i => (v i).subst σ) := by
  funext i
  cases i with
  | zero => exact Term.subst_zero _
  | succ i => exact Term.subst_unary _ _ _

theorem substTwo (σ : Fin m → Term n) (a b : Term m) :
    (fun i => (twoSlots a b i).subst σ) = twoSlots (a.subst σ) (b.subst σ) := by
  funext i
  match i with
  | 0 | 1 => rfl
  | j+2 => exact substLit _ _


theorem substGrow (σ : Fin m → Term n) (i w q : Term m) :
    (grow i w q).subst σ = grow (i.subst σ) (w.subst σ) (q.subst σ) := by
  simp only [grow,Counter.join,Successor.Data.code,Successor.Data.choose,Successor.Data.create,Successor.Data.reject,Successor.Data.close,Successor.Data.moved,Successor.Data.implication,Successor.Data.next,data,
    conditional,applyCode,applyAtCode,forceCode,instCode,denyCode,passCode,splitCode,closeCode,
    openCode,Counter.args,existsNum,body,num,successorBody,memAt,rel,reversedRel,ruleBody,slots,
    block,existsCode,sourceJoin,negCode,joinCode,tagTerm,TreeScan.push,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,substShape,substExt,substTwo,substLit]
  rfl

def seedP := Test.term (seed (.var 0 : Term 1))
def growP := Test.term (grow (.var 0 : Term 3) (.var 2) (.var 1))
def totalP := Test.term (longer (.var 1 : Term 3))

def script (i w : Term n) := Term.binary (.recNat seedP growP) i w
def total (i : Term n) := Term.binary (.recNat (constNat 1 1) totalP) i .zero

def scriptZero (w : Term n) : Proof Δ (.eq (script .zero w) (seed w)) := by
  let xs : Fin 1 → Term n := Fin.cases w Fin.elim0
  have h := Test.termEq (Δ := Δ) xs (seed (.var 0))
  simp only [seed,existsNum,body,memAt,num,existsCode,sourceJoin,TreeScan.push,joinCode,tagTerm,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,substLit,Term.subst] at h
  exact (recBase w seedP growP).eqTrans h

def scriptNext (i w : Term n) :
    Proof Δ (.eq (script (.unary .succ i) w) (grow i w (script i w))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (script i w) (Fin.cases w Fin.elim0))
  have h := Test.termEq (Δ := Δ) xs (grow (.var 0) (.var 2) (.var 1))
  rw [substGrow] at h
  exact (recStep i w seedP growP).eqTrans h

def totalZero : Proof Δ (.eq (total .zero) .one) :=
  (recBase .zero _ _).eqTrans (numeralEquation (Fin.cases .zero Fin.elim0 : Fin 1 → Term n) 1)

def totalNext (i : Term n) : Proof Δ (.eq (total (.unary .succ i)) (longer (total i))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (total i) (Fin.cases .zero Fin.elim0))
  have h := Test.termEq (Δ := Δ) xs (longer (.var 1))
  simp only [longer,Term.subst_unary,Term.subst_binary,substLit,Term.subst] at h
  exact (recStep i .zero (constNat 1 1) totalP).eqTrans h

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
