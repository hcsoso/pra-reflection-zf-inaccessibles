import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialTest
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

set_option maxHeartbeats 135000
open SeedDescent.DepthFold.Contract (clause)

def M : Term 6 := .var 0
def D : Term 6 := .var 1
def X : Term 6 := .var 2
def Y : Term 6 := .var 3
def P : Term 6 := .var 4
def Q : Term 6 := .var 5

def premises (k : Kind) (z : Term 6) (A : Formula 6) :=
  [Formula.conj (ready M) (guard k M D z),A]

def RowAt (k : Kind) (z : Term 6) (A : Formula 6) :=
  Row (premises k z A) (size M) (ctx M) (targetAt k M D z)

def certify {k : Kind} {z : Term 6} {A : Formula 6} (h : RowAt k z A) :
    Proof [] (clause A (test k) z h.code) := by
  unfold clause
  rw [atTest]
  exact .impIntro (.impIntro h.check)

def given (k : Kind) (z : Term 6) (A : Formula 6) :
    Proof (premises k z A) (Formula.conj (ready M) (guard k M D z)) :=
  .logical (.premise .zero)

def previous (k : Kind) (z : Term 6) (A : Formula 6) :
    Proof (premises k z A) A := .logical (.premise (.succ .zero))


def sameCase : RowAt .atom (split (.numeral 0) X Y) SeedDenotation.FormLink.Task.sameInput := by
  have h := given .atom (split (.numeral 0) X Y) SeedDenotation.FormLink.Task.sameInput
  have z := previous .atom (split (.numeral 0) X Y) SeedDenotation.FormLink.Task.sameInput
  have p := termProof (fst M) D z.conjLeft
  have q := termProof (fst M) D z.conjRight.conjLeft
  exact atomRow (inputs h.conjLeft) (pairOk p q) 6 (.inl rfl)
    ((SeedDenotation.atomEq _ D).eqTrans (sameEq X Y D))

def lessCase : RowAt .atom (split (.numeral 1) X Y) SeedDenotation.FormLink.Task.lessInput := by
  have h := given .atom (split (.numeral 1) X Y) SeedDenotation.FormLink.Task.lessInput
  have z := previous .atom (split (.numeral 1) X Y) SeedDenotation.FormLink.Task.lessInput
  have p := termProof (fst M) D z.conjLeft
  have q := termProof (fst M) D z.conjRight.conjLeft
  exact atomRow (inputs h.conjLeft) (pairOk p q) 7 (.inr rfl)
    ((SeedDenotation.atomEq _ D).eqTrans (smallerEq X Y D))

end ScanRule
end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
