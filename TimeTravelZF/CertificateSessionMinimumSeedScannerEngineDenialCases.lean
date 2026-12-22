import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialMix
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

namespace NumericOnly
open TreeScan Lowering
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs
open ObjectWalk (check world)
open ObjectWalk.DiagonalRead (ones accepts)
open SeedDenotation (translated tag arithmetic)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Quoted (numberBody)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j r s : Term n}

open Bounds (inForm inAtom inTerm)
open Translation (split)
open SeedDescent.DepthFold (Check Blueprint Contract)
open SeedDenotation (termProof formProof atomEq sameEq smallerEq exEq negEq andEq pairOk)
namespace ScanRule
variable {z : Term n}

def plan := update SeedDenotation.FormLink.Task.blueprint sameCase.code lessCase.code
  atomicCase.code negativeCase.code bothAtCase.code existsAtCase.code

def casesProof : contract.Cases plan :=
  mix SeedDenotation.FormLink.Task.casesProof (test .atom) (test .form)
    sameCase.code lessCase.code atomicCase.code negativeCase.code bothAtCase.code existsAtCase.code
    sameRule lessRule atomicRule negativeRule bothAtRule existsAtRule
end ScanRule
end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
