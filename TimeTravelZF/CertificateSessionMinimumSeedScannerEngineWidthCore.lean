import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthArg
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

namespace Trace
open ObjectWalk.DiagonalRead (accepts)


open Quote.Embed (render)
open ObjectWalk.DiagonalRead (widthTest openBinder)
open Script.Counter (block)

def argsEq : Proof hypotheses (.eq TupleCode.args (.binary TupleCode.blocks (.var 0) MatrixCode.bodyTerm)) :=
  let σ := Scan.slots (.var (n := 2) 0) (.var 1)
  binaryComp TupleCode.blocks (.proj 0) MatrixCode.body σ (.equation (.proj 0 σ)) (.refl _)

def matrixLink (ctx : Proof hypotheses (envOk width G)) :
    Quote.Link hypotheses width G GroupCode.matrix (render Quote.Expose.matrix) :=
  Quote.Embed.matrixLink ctx (show Proof hypotheses (Uniform.admissible (.var 0) (.var 1))
    from .logical (.premise .zero))


def matrixCore (ctx : Proof hypotheses (envOk width G))
    (h : Row hypotheses width G (fits GroupCode.matrix (number width))) :
    Row hypotheses width G (fits GroupCode.core (number width)) := by
  let sub := joined ctx (CodeValidity.matrixOk width) denialOk h (NumericOnly.widthRow ctx)
  exact joined ctx (CodeValidity.leastOk width) (Groups.joinOk (CodeValidity.matrixOk width) denialOk)
    (least ctx (.var 0)) sub

def grouped (k : Nat) (ctx : Proof hypotheses (envOk width G))
    (h : Row hypotheses width G (fits GroupCode.matrix (number width))) :
    Sweep.Input k G where
  least := Inherit.leastHit k ctx
  matrix := Quote.Embed.matrixHit k ctx
  denial := Inherit.denialHit k ctx
  inputs := Inherit.inputs k ctx
  target := rowsFit ctx Groups.coreOk (matrixCore ctx h)

def viaArgs (k : Nat) (ctx : Proof hypotheses (envOk width G))
    (h : Row hypotheses width G (fits (render TupleCode.args) (number .one))) : Sweep.Input k G := by
  have r : Row hypotheses width G (fits (render MatrixCode.bodyTerm) (number width)) :=
    argWidth ctx (Sequence.preparedAt k) h argsEq
  exact grouped k ctx (bodyWidth ctx width r Quote.Embed.bodyEq (matrixLink ctx))

end Trace
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
