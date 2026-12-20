import TimeTravelZF.CertificateCompileTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RootCut
open Program Stopping Coding PRLogic PRA Assembly Scan
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Lowering
open TreeScan.Travel.Agreement
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Transfer
open Pattern (eval)
variable {n m : Nat}


def targetFor (f : Nat) (num pack : Program 1) :=
  Target.binary f (num.apply₁ (.proj 1)) (pack.apply₁ (.proj 0))
def target := Term.binary
  (targetFor (program .conclusionAt) Target.numerals Target.tuple) (.var (n := 2) 0) (.var 1)

theorem targetForEval (f : Nat) (num pack : Program 1) (m e : Nat) :
    (targetFor f num pack).eval (two m e) =
      TI.binaryApp f (num.eval (Fin.cases e Fin.elim0)) (pack.eval (Fin.cases m Fin.elim0)) := by
  rw [targetFor,Target.binaryEq,app₁,app₁,Program.project,Program.project,first₂,last₂]

theorem targetEval (m : Nat) (A : Signed.Formula) :
    eval (two m A.code) target = term (Tuple.target A (Reflection.variables m)) := by
  refine (Layout.generic _ m A.code).trans ?_
  rw [targetForEval]
  change TI.binaryApp _ (Target.N A.code) (Target.packed m) = _
  rw [Target.numeralEq _ (m+1),Target.packedEq]
  rfl

def frame (k : Nat) (p a z l : Term n) :=
  let g := push z (Denial.context k)
  cutCell (rendered a) g l (Specialize.oldTree k p a (deniedCtx (rendered a) g))

theorem contextSub (k : Nat) (τ : Fin n → Term m) :
    (Denial.context k).subst τ = Denial.context k := by
  cases k with
  | zero => exact Term.subst_zero _
  | succ j =>
    simp only [Denial.context,Theory.Compile.base,push,ClosedUse.form,Term.subst_binary,Term.subst_zero]

theorem frameSub (k : Nat) (τ : Fin n → Term m) (p a z l : Term n) :
    (frame k p a z l).subst τ =
      frame k (p.subst τ) (a.subst τ) (z.subst τ) (l.subst τ) := by
  simp only [frame,Specialize.oldTree,cutCell,rendered,deniedCtx,push,unaryCell,tagTerm,
    Stock.cellTerm,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Pattern.substNum,contextSub]

def four (p a z l : Term n) : Fin 4 → Term n :=
  Fin.cases p (Fin.cases a (Fin.cases z (Fin.cases l Fin.elim0)))

def data (k : Nat) (z l : Term 2) :=
  Pattern.expr (four (cons .zero .zero) target z l) (frame k (.var 0) (.var 1) (.var 2) (.var 3))

def symbol (k : Nat) (z l : Term 2) := Term.unary CompileTerm.compiler (data k z l)

def branch (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let xs := Reflection.variables m
  Specialize.tree A xs (Specialize.arity A ok)
    (push (rendered (Tuple.target A xs)) (Specialize.context k A xs))

theorem dataEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {z l : Term 2}
    (hz : eval (two m A.code) z = term (Specialize.denial A (Reflection.variables m)))
    (hl : eval (two m A.code) l = term (branch k A ok)) :
    eval (two m A.code) (data k z l) =
      term (Specialize.combined k A (Reflection.variables m) (Specialize.arity A ok) (.var 0)) := by
  let xs := Reflection.variables m
  let τ := four (.var (n := m+1) 0) (Tuple.target A xs) (Specialize.denial A xs) (branch k A ok)
  unfold data
  refine (Pattern.exprEval _ _ τ ?_ _).trans ?_
  · intro i
    exact Fin.cases rfl (Fin.cases (targetEval m A) (Fin.cases hz
      (Fin.cases hl (fun j => Fin.elim0 j)))) i
  · rw [frameSub]
    rfl

theorem symbolEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {z l : Term 2}
    (hz : eval (two m A.code) z = term (Specialize.denial A (Reflection.variables m)))
    (hl : eval (two m A.code) l = term (branch k A ok)) :
    eval (two m A.code) (symbol k z l) = program (Specialize.rootProgram k A ok) :=
  CompileTerm.applied _ (dataEval k A ok hz hl)

end TimeTravelZF.Arithmetic.Certificate.RootCut