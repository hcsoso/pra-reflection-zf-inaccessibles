import TimeTravelZF.CertificateTargetFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Target
open Program Stopping Coding PRLogic Inaccessible
open Base.Equations (literal)

def iterate (base : Nat) (step : P) := Program.recNat (constNat 0 base) step
theorem iterZero (b : Nat) (step : P) :
    (iterate b step).eval (Fin.cases 0 Fin.elim0) = b :=
  eval_constNat (m := 0) b Fin.elim0
theorem iterSucc (b : Nat) (step : P) (i : Nat) :
    (iterate b step).eval (Fin.cases (i+1) Fin.elim0) =
      step.eval (two i ((iterate b step).eval (Fin.cases i Fin.elim0))) := by
  change step.eval (Fin.cases i (Fin.cases _ (fun j : Fin 0 =>
    (Fin.cases (i+1) Fin.elim0 : Fin 1 → Nat) j.succ))) = _
  simp only [Fin.cases_succ]
  rfl

def numerals := iterate literal (unary (program .succ) (.proj 1))
def N (i : Nat) := numerals.eval (Fin.cases i Fin.elim0)

theorem startNat : N 0 = literal := iterZero literal _
theorem stepNat (i : Nat) : N (i+1) = TI.unaryApp (program .succ) (N i) :=
  (iterSucc literal (unary (program .succ) (.proj 1)) i).trans (unaryEq _ (.proj 1) (two i (N i)))

theorem numeralEq (i n : Nat) : N i = term (Term.numeral (n := n) i) := by
  induction i with
  | zero => exact startNat
  | succ i ih => rw [stepNat,ih]; rfl

def tupleStep (b i : Nat) := TI.binaryApp (program .nodeCode) i b
def tupleFor (f : Nat) := iterate literal
  (binary f (wrapP 0 (succ.apply₁ (.proj 0))) (.proj 1))
def tuple := tupleFor (program .nodeCode)
def packed (m : Nat) := tuple.eval (Fin.cases m Fin.elim0)
def vars (m : Nat) := (List.range m).map (fun i => node 0 (i+1))

theorem tupleForEq (f m : Nat) :
    (tupleFor f).eval (Fin.cases (m+1) Fin.elim0) = TI.binaryApp f (node 0 (m+1))
      ((tupleFor f).eval (Fin.cases m Fin.elim0)) := by
  rw [tupleFor,iterSucc,binaryEq,wrapEq,Symbol.succEval,project,project,first₂,last₂]

theorem tupleSucc (m : Nat) :
    packed (m+1) = tupleStep (packed m) (node 0 (m+1)) := tupleForEq (program .nodeCode) m

theorem tupleEval (m : Nat) : packed m = (vars m).foldl tupleStep literal := by
  induction m with
  | zero => exact iterZero literal (binary (program .nodeCode) (wrapP 0 (succ.apply₁ (.proj 0))) (.proj 1))
  | succ m ih =>
    rw [tupleSucc,ih,vars,vars,List.range_succ,List.map_append,List.foldl_append]
    rfl

theorem packCode {n : Nat} (xs : List (Term n)) (b : Term n) :
    term (xs.foldl (fun a t => Term.binary .nodeCode t a) b) =
      (xs.map term).foldl tupleStep (term b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih]; rfl

theorem variablesCode (m : Nat) : (Reflection.variables m).map term = vars m := by
  apply List.ext_getElem
  · simp [Reflection.variables,vars]
  · intro i l r
    simp [Reflection.variables,vars,term]

theorem packedEq (m : Nat) :
    packed m = term (Theory.packed (Reflection.variables m)) := by
  rw [tupleEval,Theory.packed,packCode,variablesCode]
  rfl

def premiseFor (f g : Nat) (num pack : Program 1) := wrapP 1 (pair
  (binary f (c (node 0 0))
    (binary g (num.apply₁ (.proj 1)) (pack.apply₁ (.proj 0))))
  (c TI.unitCode))

def premiseCodeFor (f g m e : Nat) (num pack : Program 1) :=
  node 1 (node (TI.binaryApp f (node 0 0)
    (TI.binaryApp g (num.eval (Fin.cases e Fin.elim0)) (pack.eval (Fin.cases m Fin.elim0)))) TI.unitCode)

theorem premiseValueFor (f g m e : Nat) (num pack : Program 1) :
    (premiseFor f g num pack).eval (two m e) = premiseCodeFor f g m e num pack := by
  simp only [premiseFor,wrapEq,pairEq,binaryEq,app₁,cEq,project,first₂,last₂]
  rfl

def premiseP (f : Nat) := premiseFor f (program .conclusionAt) numerals tuple
def premiseCode (f m e : Nat) :=
  node 1 (node (TI.binaryApp f (node 0 0)
    (TI.binaryApp (program .conclusionAt) (N e) (packed m))) TI.unitCode)

theorem premiseValue (f m e : Nat) :
    (premiseP f).eval (two m e) = premiseCode f m e :=
  premiseValueFor f (program .conclusionAt) m e numerals tuple

theorem premiseEq (k m : Nat) (A : Signed.Formula) :
    (premiseP (program (Theory.check k))).eval (two m A.code) = formula (Theory.premise k m A) := by
  rw [premiseValue,premiseCode,numeralEq _ (m+1),packedEq]
  rfl

def openFor (f : Nat) (a : P) :=
  wrapP 3 (pair (premiseP f) (a.apply₂ (.proj 1) (.zero 2)))
def closeFor (u : P) := closeProgram.apply₂ (succ.apply₁ (.proj 0)) u
def matrix (k : Nat) := openFor (program (Theory.check k)) formP
def statement (k : Nat) := closeFor (matrix k)

theorem openValue (f m e : Nat) (a : P) :
    (openFor f a).eval (two m e) =
      node 3 (node ((premiseP f).eval (two m e)) (a.eval (two e 0))) := by
  rw [openFor,wrapEq,pairEq,app₂,project,last₂,Symbol.zeroEval]

theorem matrixEq (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    (matrix k).eval (two m A.code) = formula (Scan.openMatrix k m A) := by
  rw [matrix,openValue,premiseEq,rootEq m A ok]
  rfl

theorem closeValue (u : P) (m e : Nat) :
    (closeFor u).eval (two m e) = wrap (m+1) (u.eval (two m e)) := by
  rw [closeFor,app₂,Symbol.succEval,project,first₂]
  rfl

theorem statementEq (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    (statement k).eval (two m A.code) = Induction.Checked.statement k m A := by
  rw [statement,closeValue,matrixEq k m A ok,Induction.Checked.statement,Scan.reflectionCode]

end TimeTravelZF.Arithmetic.Certificate.Target