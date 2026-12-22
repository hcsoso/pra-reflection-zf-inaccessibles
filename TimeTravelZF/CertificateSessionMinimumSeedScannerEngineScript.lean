import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineExposure
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 30000
set_option pp.maxSteps 120
namespace Unary
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering
open SeedInput
def omitLast := four (.var (n := 4) 0) (.var 1) (.var 2) (.var 2)
theorem drop (a b c d e : Term 2) (x : Term 4) (eq : x.subst omitLast = x) :
    Pattern.expr (four a b c d) x = Pattern.expr (four a b c e) x := by
  have h (v : Term 2) : Pattern.expr (four a b c v) x = Pattern.expr (four a b c c) x := by
    have u := plugged (four a b c v) omitLast x
    rw [eq] at u
    refine u.trans ?_
    congr 1
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) j <;> rfl
  exact (h d).trans (h e).symm

def stages (k : Nat) (r : Term 2) := four TupleCode.omega TupleCode.args (TupleCode.entry k) r

theorem needChange (x y z t r : Term 2) : needAt (four x y z t) = needAt (four x y z r) := by
  refine Eq.trans (needEq (four x y z t)) (Eq.trans ?_ (needEq (four x y z r)).symm)
  let a := Term.binary .contextMember (.var (n := 4) 2)
    (tagTerm 10 (joinCode 9 (rendered (.var 0)) (rendered (.var 1))))
  have e : a.subst omitLast = a := by
    simp only [a,tagTerm,joinCode,rendered,Term.subst_binary,Term.subst_unary,Pattern.substNum]
    rfl
  have e₀ := congr (congrArg (fun x => equals x) (drop x y z t r a e)) (drop x y z t r .one (by rw [Term.subst_one]))
  exact e₀

theorem needDrop (k : Nat) (r : Term 2) : needAt (dataAt k) = needAt (stages k r) :=
  needChange TupleCode.omega TupleCode.args (TupleCode.entry k) RootCut.target r

theorem inputDrop (k : Nat) (r : Term 2) :
    TupleCode.initial k = Pattern.expr (stages k r)
      (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2)) := by
  refine drop TupleCode.omega TupleCode.args (TupleCode.entry k) (TupleCode.entry k) r (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2)) ?_
  simp only [Tuple.context,push,imageOf,tagTerm,joinCode,rendered,Term.subst_binary,Term.subst_unary,Pattern.substNum]
  rfl

theorem entryChange (k : Nat) (x t z l : Term 2) :
    Pattern.expr (four t z t z) (TupleCode.front k (.var 0) (.var 1)) =
      Pattern.expr (four x t z l) (push Initial.target (Initial.base k)) := by
  let τ := four (.var (n := 4) 1) (.var 2) (.var 1) (.var 2)
  let a := TupleCode.front k (.var (n := 4) 0) (.var 1)
  have e : a.subst τ = push Initial.target (Initial.base k) := by
    simp only [a,TupleCode.front,push,rendered,Term.subst_binary,Term.subst_unary,RootCut.contextSub]
    rfl
  refine Eq.trans ?_ (Eq.trans (plugged (four x t z l) τ a).symm (congrArg (Pattern.expr (four x t z l)) e))
  refine congrArg (fun w => Pattern.expr w a) ?_
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) j <;> rfl

theorem entryEq (k : Nat) (u : Term 2) :
    TupleCode.entry k = Pattern.expr (Initial.inputs k u) (push Initial.target (Initial.base k)) :=
  entryChange k (cons .zero .zero) RootCut.target DenialCode.code (SeedInput.safe width (script k u))

def arityOne (r : Term 2) := Pattern.form (direct (fun _ : Fin 1 => r)) (WidthScan.valid (.var 0) .one)

def scriptRead (k : Nat) (ctx : Proof hypotheses (envOk width G))
    (u : Proof hypotheses (symbolOk (.numeral 3) U))
    (ex : Row hypotheses width G (compareAt (dataAt k)))
    (l : Term 2) (h : Proof hypotheses (expression width l))
    (child : Row hypotheses width G (reads (ScannerCode.scanner U) (TupleCode.resume k l) (TupleCode.initial k))) :
    Row hypotheses width G (reads (ScannerCode.scanner U) (TupleCode.script k l) (TupleCode.entry k)) := by
  let r := TupleCode.resume k l
  let pos := targetNeed k ctx ex
  have q := (congrArg (Row hypotheses width G) (needDrop k r)).mp pos
  have c := (congrArg (fun x => Row hypotheses width G (reads (ScannerCode.scanner U) r x))
    (inputDrop k r)).mp child
  exact openedAt (v := stages k r) ctx u (fourOk (Matrix.omegaOk width) Matrix.argsOk (Sequence.entryOk k) (Sequence.resumeOk k h))
    q c

def scriptWidth (k : Nat) (ctx : Proof hypotheses (envOk width G))
    (l : Term 2) (h : Proof hypotheses (expression width l))
    (child : Row hypotheses width G (arityOne (TupleCode.resume k l))) :
    Row hypotheses width G (Initial.widthCode (TupleCode.script k l)) :=
  widthOpened (v := stages k (TupleCode.resume k l)) ctx (fourOk (Matrix.omegaOk width) Matrix.argsOk (Sequence.entryOk k) (Sequence.resumeOk k h)) child

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
