import TimeTravelZF.CertificateDenialFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.RootCut
open Program Stopping Coding PRLogic PRA Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Lowering
open TreeScan.Travel.Agreement
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Transfer
open Pattern (eval)
variable {n m : Nat}


def script (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let xs := Reflection.variables m
  let z := Specialize.denial A xs
  let g := push (rendered (Tuple.target A xs)) (Specialize.context k A xs)
  let h := Tuple.result A xs g
  Tuple.script A xs g (Assemble.branch A xs z h
    (Specialize.finishTree A xs (Specialize.arity A ok) (push (Assemble.goal A xs z) h)))

def compile (s : Term 2) :=
  RootCode.application Uniform.width (.unary CompileTerm.compiler s) Uniform.width

theorem compileEval (e : Nat) (t : Term (m+1)) {s : Term 2}
    (h : eval (two m e) s = term t) :
    eval (two m e) (compile s) = term (.app (Travel.Inputs.Test.term t) Term.var) :=
  (RootCode.applicationEval _ _ _ _ (Travel.Inputs.Test.term t) 0 rfl
    (CompileTerm.applied _ h) rfl).trans (congrArg term (Pattern.upZero _))

def root (k : Nat) (s : Term 2) := symbol k DenialCode.code (compile s)

theorem rootEval (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {s : Term 2}
    (hs : eval (two m A.code) s = term (script k A ok)) :
    eval (two m A.code) (root k s) = program (Specialize.rootProgram k A ok) :=
  symbolEval k A ok (DenialCode.exactCode m A ok) (compileEval _ _ hs)

end TimeTravelZF.Arithmetic.Certificate.RootCut