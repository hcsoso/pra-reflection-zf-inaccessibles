import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupFeed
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
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

namespace Sweep
open ObjectWalk.DiagonalRead (accepts)

variable {k : Nat}
structure Input (k : Nat) (g : Term 2) where
  least : Row hypotheses width g (has GroupCode.least (GroupCode.log k))
  matrix : Row hypotheses width g (has GroupCode.matrix (GroupCode.log k))
  denial : Row hypotheses width g (has DenialCode.code (GroupCode.log k))
  inputs : initialHits hypotheses g (.var 0) (GroupCode.log k)
  target : Row hypotheses width g (fits GroupCode.target (number width))

def moveToEnd (env : Proof hypotheses (envOk width G)) (k : Nat)
    (ha : Proof hypotheses (expression width A)) (r : Row hypotheses width G (has A (GroupCode.log k))) :
    Row hypotheses width G (has A (logAt k)) :=
  propagate env (Groups.preparedAt k) ha (withinSelf _)
    (extend env ha Groups.targetOk (Sequence.contextOk k) r)

def derive (env : Proof hypotheses (envOk width G)) (r : Input k G) : Facts k G where
  least := moveToEnd env k (CodeValidity.leastOk width) r.least
  matrix := moveToEnd env k (CodeValidity.matrixOk width) r.matrix
  denial := moveToEnd env k denialOk r.denial
  pair := pairWidth env (CodeValidity.leastOk width)
    (Groups.joinOk (CodeValidity.matrixOk width) denialOk) (Groups.preparedAt k) r.target
  target := r.target
  inputs := allHits env (Groups.preparedAt k) (Sequence.contextOk k) r.inputs
  rows := allWidths env (Groups.preparedAt k) r.target

def leftBook (k : Nat) (u : Term 2) :=
  BookCode.insert k (OpenCode.assemble u) (ObjectCode.chain k)

def through (E : Engines) (k : Nat) (u : Term 2) (env : Proof hypotheses (envOk width G))
    (valid : Proof hypotheses (symbolOk (.numeral 2) u))
    (chain : Proof hypotheses (expression width (ObjectCode.chain k))) (r : Input k G)
    (scan : Row hypotheses width G (Carry.read (E.arm k u) (leftBook k u) (BookCode.entry k)))
    (bound : Row hypotheses width G (wide (leftBook k u) (number width))) :
    Unary.Continuation E k u G := by
  let ok := Groups.insertOk k (CodeValidity.assemble valid) chain
  let facts := derive env r
  exact Carry.throughTuple E k u env (Groups.cutOk k ok)
    (readCut env (E.armValid k u) facts ok scan)
    (boundCut env (E.armValid k u) facts ok bound)

end Sweep
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
