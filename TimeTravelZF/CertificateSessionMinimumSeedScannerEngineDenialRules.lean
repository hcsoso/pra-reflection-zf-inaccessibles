import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialSteps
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

def blueprint : Blueprint where
  variableAt := SeedDenotation.FormLink.Task.variableAtCase.code
  literal := SeedDenotation.FormLink.Task.literalCase.code
  successor := SeedDenotation.FormLink.Task.successorCase.code
  plus := SeedDenotation.FormLink.Task.plusCase.code
  times := SeedDenotation.FormLink.Task.timesCase.code
  same := sameCase.code
  less := lessCase.code
  atomic := atomicCase.code
  negative := negativeCase.code
  bothAt := bothAtCase.code
  existsAt := existsAtCase.code


open SeedDescent.DepthFold.Contract (clause)
def sameRule : Proof [] (clause SeedDenotation.FormLink.Task.sameInput (test .atom) (split (.numeral 0) X Y) sameCase.code) :=
  @certify .atom (split (.numeral 0) X Y) SeedDenotation.FormLink.Task.sameInput sameCase

def lessRule : Proof [] (clause SeedDenotation.FormLink.Task.lessInput (test .atom) (split (.numeral 1) X Y) lessCase.code) :=
  @certify .atom (split (.numeral 1) X Y) SeedDenotation.FormLink.Task.lessInput lessCase

def atomicRule : Proof [] (clause atomicInput (test .form) (cons (.numeral 0) X) atomicCase.code) :=
  @certify .form (cons (.numeral 0) X) atomicInput atomicCase

def negativeRule : Proof [] (clause negativeInput (test .form) (cons (.numeral 1) X) negativeCase.code) :=
  @certify .form (cons (.numeral 1) X) negativeInput negativeCase

def bothAtRule : Proof [] (clause bothAtInput (test .form) (split (.numeral 2) X Y) bothAtCase.code) :=
  @certify .form (split (.numeral 2) X Y) bothAtInput bothAtCase

def existsAtRule : Proof [] (clause existsAtInput (test .form) (cons (.numeral 3) X) existsAtCase.code) :=
  @certify .form (cons (.numeral 3) X) existsAtInput existsAtCase
end ScanRule
end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
