import TimeTravelZF.CertificateSessionMinimumSeedScannerValid
import TimeTravelZF.CertificateSessionMinimumSeedDenotationValid
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Inaccessible Transfer
open CompileTerm.Checked (valid)
open SeedDenotation (translated)
open Scan.MP

def script (k : Nat) (u : Term 2) := TupleCode.script k
  (GroupCode.cut k (BookCode.insert k (OpenCode.assemble u) (ObjectCode.chain k)))

def guardedRoot (k : Nat) (u : Term 2) := RootCut.root k (safe width (script k u))

theorem scriptEval (k : Nat) (u : Term 2) (h : Reads u) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (Stopping.two m A.code) (script k u) = term (RootCut.script k A ok) :=
  TupleCode.scriptEval k A ok (GroupCode.branchEq k A ok
    (BookCode.insertEval k A ok (OpenCode.addressEq ok (h m A ok)) (ObjectCode.chainEval k A ok)))

theorem guardedRootEval (k : Nat) (u : Term 2) (h : Reads u) :
    Uniform.RootSymbol k (guardedRoot k u) :=
  fun _ A ok => RootCut.rootEval k A ok (safeEval _ _ rfl (scriptEval k u h A ok))

def targetEq : Proof hypotheses (.eq RootCut.target
    (Translation.bin (program .conclusionAt) (.unary Target.numerals (.var 1)) (.unary Target.tuple (.var 0)))) := by
  let xs := Uniform.slots (.var (n := 2) 0) (.var 1)
  exact binaryAt _ (unaryComp Target.numerals _ xs (.equation (.proj 1 xs)))
    (unaryComp Target.tuple _ xs (.equation (.proj 0 xs)))

def denialEq : Proof hypotheses (.eq DenialCode.code (SeedDenotation.tag 8 (translated (.var 1) .zero))) := by
  let xs := Uniform.slots (.var (n := 2) 0) (.var 1)
  exact SeedDenotation.tagEq 8 (binaryComp DenialCode.formP _ _ xs (.equation (.proj 1 xs)) (.equation (.zero xs)))

def targetOk : Proof hypotheses (expression width RootCut.target) :=
  moveExpr targetEq (appTwo .conclusionAt (numeralOk _ _) (packedOk _))

def denialOk : Proof hypotheses (expression width DenialCode.code) :=
  moveExpr denialEq (SeedDenotation.tagOk 8 (SeedDenotation.actualProof (.logical (.premise .zero))))

def rootValid (k : Nat) {s : Term 2} (h : Proof hypotheses (expression width s)) :
    Proof hypotheses (symbolOk width (RootCut.root k s)) := by
  have lt : Proof hypotheses (lower width .one) :=
    withinOf ((succAdd .zero (.var 0)).eqTrans (mapOne .succ (zeroAdd _)))
  have hc : Proof hypotheses (expression width (RootCut.compile s)) :=
    RootCode.applyOk (valid h) 0
  let xs := RootCut.four (cons .zero .zero) RootCut.target DenialCode.code (RootCut.compile s)
  have args : ∀ i, Proof hypotheses (expression width (xs i)) :=
    Fin.cases (variableOk lt) (Fin.cases targetOk (Fin.cases denialOk (Fin.cases hc (fun i => Fin.elim0 i))))
  exact valid (Pattern.exprProof _ args (RootCut.frame k (.var 0) (.var 1) (.var 2) (.var 3)))

def rootOk (k : Nat) (u : Term 2) : Proof hypotheses (symbolOk width (guardedRoot k u)) :=
  rootValid k (safeOk _ _)

def inputEq (k : Nat) (u : Term 2) (d : Nat) :
    Proof hypotheses (.eq (RootCode.root width (guardedRoot k u) d)
      (RootCode.application width (guardedRoot k u) (Pattern.width width d))) :=
  RootCode.yes _ _ (rootOk k u)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
