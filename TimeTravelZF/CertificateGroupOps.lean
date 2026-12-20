import TimeTravelZF.CertificateGroupRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GroupCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)
open TupleCode (loop advance enter first rest firstEval restEval params save run runEval
  binaryEval call callEq predEval fourEval)
open EmbeddedCode (sameP sameValue matrixValue leastValue)
variable {m : Nat}
open TupleCode (ctx stack zeroEval packParams)
open Lowering

def operation (f : Term 4 → Term 4 → Term 4 → Term 4 → Term 4) (i b g r : Term n) :=
  Pattern.expr (four i b g r) (f (.var 0) (.var 1) (.var 2) (.var 3))
def base (a b z g : Term n) :=
  let p := joinCode 9 b z
  Assemble.withTail a p g (TreeScan.terminal b z (deniedCtx p g))
def deny (b g _ _ : Term n) := deniedCtx b g

variable {ρ : Fin n → Nat} {i b g r : Term n} {I B G R : Term m}
theorem opEq {f : Term 4 → Term 4 → Term 4 → Term 4 → Term 4} {out : Term m}
    (hi : eval ρ i = term I) (hb : eval ρ b = term B) (hg : eval ρ g = term G) (hr : eval ρ r = term R)
    (e : (f (.var 0) (.var 1) (.var 2) (.var 3)).subst (four I B G R) = out) :
    eval ρ (operation f i b g r) = term out := by
  refine (Pattern.exprEval _ _ (four I B G R) ?_ _).trans (congrArg term e)
  intro l
  exact Fin.cases hi (Fin.cases hb (Fin.cases hg (Fin.cases hr (fun u => Fin.elim0 u)))) l

theorem denyEq (hb : eval ρ b = term B) (hg : eval ρ g = term G) :
    eval ρ (operation deny b g b g) = term (deniedCtx B G) := by
  refine opEq hb hg hb hg ?_
  simp only [deny,deniedCtx,push,tagTerm,Term.subst_binary,Pattern.substNum,Term.subst]
  rfl

theorem withTailEq (hi : eval ρ i = term I) (hb : eval ρ b = term B)
    (hg : eval ρ g = term G) (hr : eval ρ r = term R) :
    eval ρ (operation Assemble.withTail i b g r) = term (Assemble.withTail I B G R) := by
  refine opEq hi hb hg hr ?_
  simp only [Assemble.withTail,TreeScan.terminal,clashCell,deniedCtx,joinCode,cutCell,Stock.cellTerm,push,tagTerm,
    Term.subst_binary,Term.subst_zero,Pattern.substNum,Term.subst]
  rfl

theorem baseEq (hi : eval ρ i = term I) (hb : eval ρ b = term B)
    (hg : eval ρ g = term G) (hr : eval ρ r = term R) :
    eval ρ (operation base i b g r) = term (base I B G R) := by
  refine opEq hi hb hg hr ?_
  simp only [base,Assemble.withTail,TreeScan.terminal,clashCell,deniedCtx,joinCode,cutCell,Stock.cellTerm,push,tagTerm,
    Term.subst_binary,Term.subst_zero,Pattern.substNum,Term.subst]
  rfl

theorem cutEq (hi : eval ρ i = term I) (hb : eval ρ b = term B)
    (hg : eval ρ g = term G) (hr : eval ρ r = term R) :
    eval ρ (operation cutCell i b g r) = term (cutCell I B G R) := by
  refine opEq hi hb hg hr ?_
  simp only [cutCell,Stock.cellTerm,tagTerm,
    Term.subst_binary,Pattern.substNum,Term.subst]
  rfl

def least : Term 2 := value (.unary EmbeddedCode.least (.var 0))
def matrix : Term 2 := value (.binary EmbeddedCode.matrix (.var 0) (.var 1))
def join (a b : Term n) := Term.binary joinP a b
def core := join least (join matrix DenialCode.code)
def target : Term 2 := .binary rows (.var 0) core

theorem unaryEval (ρ : Fin n → Nat) (p : Program 1) (x : Term n) :
    eval ρ (.unary p x) = call p (eval ρ x) := rfl
theorem leastEval (m e : Nat) :
    eval (two m e) least = term (Assemble.least (n := m+1) m) := by
  unfold least Assemble.least
  refine valueEq ?_
  rw [unaryEval,show eval (two m e) (.var 0) = m from rfl]
  exact leastValue m

theorem matrixEval (m : Nat) (A : Signed.Formula) :
    eval (two m A.code) matrix = term (Tuple.matrix (n := m+1) A m) :=
  valueEq ((Layout.generic _ _ _).trans (matrixValue m A))

theorem joinEval (hi : eval ρ i = term I) (hb : eval ρ b = term B) :
    eval ρ (join i b) = term (joinCode 9 I B) := by
  rw [join,binaryEval,hi,hb,joinValue]

def z (A : Signed.Formula) (m : Nat) := Specialize.denial A (Reflection.variables m)
def body (A : Signed.Formula) (m : Nat) := Assemble.core A m (z A m)
theorem coreEval (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) core = term (body A m) :=
  joinEval (leastEval _ _) (joinEval (matrixEval _ _) (DenialCode.exactCode m A ok))

theorem varEq (m e : Nat) : eval (two m e) (.var 0) = m := rfl
theorem targetEval (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (two m A.code) target = term (Assemble.goal A (Reflection.variables m) (z A m)) := by
  rw [target,binaryEval,varEq,coreEval A ok,rowsEq _ _ (Nat.le_refl m),Assemble.goal,
    show (Reflection.variables m).length = m by simp [Reflection.variables]]
  rfl

end TimeTravelZF.Arithmetic.Certificate.GroupCode