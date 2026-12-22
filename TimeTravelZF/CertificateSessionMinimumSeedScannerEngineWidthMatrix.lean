import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthCore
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

def beginWidth {X Y Z T : Term 2} (ctx : Proof hypotheses (envOk width G))
    (hx : Proof hypotheses (expression width X)) (hy : Proof hypotheses (expression width Y))
    (hz : Proof hypotheses (expression width Z)) (ht : Proof hypotheses (expression width T))
    (q : Row hypotheses width G (Unary.compareAt (four X Y Z T)))
    (h : Row hypotheses width G (fits (render T) (number .zero))) :
    Row hypotheses width G (fits (render Y) (number .one)) :=
  firstWidth (four X Y Z T) ctx (fourOk hx hy hz ht) q h

def input (k : Nat) (u : Term 2) (ctx : Proof hypotheses (envOk width G))
    (src : Row hypotheses width G (Uniform.source k)) : Sweep.Input k G :=
  viaArgs k ctx (beginWidth ctx (Matrix.omegaOk width) Matrix.argsOk (Sequence.entryOk k) targetOk
    (SeedScanner.expose k ctx) (rootAccepted k u ctx src))

def through (E : Engines) (k : Nat) (u : Term 2) (env : Proof hypotheses (envOk width G))
    (src : Row hypotheses width G (Uniform.source k))
    (valid : Proof hypotheses (symbolOk (.numeral 2) u))
    (chain : Proof hypotheses (expression width (ObjectCode.chain k)))
    (scan : Row hypotheses width G (Carry.read (E.arm k u) (Sweep.leftBook k u) (BookCode.entry k)))
    (bound : Row hypotheses width G (wide (Sweep.leftBook k u) (number width))) :
    Unary.Continuation E k u G :=
  Sweep.through E k u env valid chain (input k u env src) scan bound

end Trace
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
