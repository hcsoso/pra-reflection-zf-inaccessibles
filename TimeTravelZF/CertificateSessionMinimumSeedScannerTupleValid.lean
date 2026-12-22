import TimeTravelZF.CertificateSessionMinimumSeedScannerBack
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
set_option maxHeartbeats 130000

namespace Sequence
open Scan.MP (lhs rhs)
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

open TupleCode (first rest ctx stack run blocks build down ascend)
open RootCut (four)
variable {u v z p t h c : Term n}

def assemble (t : Term 4)
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (hd : Proof Δ (expression w d)) :
    Proof Δ (expression w (Pattern.expr (four a b c d) t)) :=
  Pattern.exprProof (four a b c d)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd (fun i => Fin.elim0 i))))) t

def entryOk (k : Nat) : Proof hypotheses (expression width (TupleCode.entry k)) :=
  assemble (TupleCode.front k (.var 0) (.var 1)) targetOk denialOk targetOk denialOk

def initialOk (k : Nat) : Proof hypotheses (expression width (TupleCode.initial k)) :=
  assemble (Transfer.Tuple.context (TreeScan.rendered (.var 0)) (TreeScan.rendered (.var 1)) (.var 2))
    (Matrix.omegaOk width) Matrix.argsOk (entryOk k) (entryOk k)

def preparedAt (k : Nat) :
    Proof hypotheses (prepared (.var 0) MatrixCode.bodyTerm (TupleCode.initial k)) :=
  .conjIntro (Matrix.bodyOk width (slots (.var 0) (.var 1))) (initialOk k)

def contextOk (k : Nat) :
    Proof hypotheses (expression width (ctx (TupleCode.saved k))) :=
  (((pass (.var 0) MatrixCode.bodyTerm (TupleCode.initial k) (.var 0)).impElim (preparedAt k)).impElim (withinSelf _)).conjRight.conjRight

def resumeOk (k : Nat) {l : Term 2} (v : Proof hypotheses (expression width l)) :
    Proof hypotheses (expression width (TupleCode.resume k l)) :=
  ((((reversePass (.var 0) MatrixCode.bodyTerm (TupleCode.initial k) l (.var 0)).impElim (preparedAt k)).impElim v).impElim (withinSelf _)).conjRight

def scriptOk (k : Nat) {l : Term 2} (v : Proof hypotheses (expression width l)) :
    Proof hypotheses (expression width (TupleCode.script k l)) :=
  assemble (Transfer.Tuple.openCell (TreeScan.rendered (.var 0)) (TreeScan.rendered (.var 1)) (.var 2) (.var 3))
    (Matrix.omegaOk width) Matrix.argsOk (entryOk k) (resumeOk k v)
end Sequence
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
