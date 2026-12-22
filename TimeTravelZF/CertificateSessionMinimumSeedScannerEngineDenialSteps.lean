import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialAtoms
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

def atomicInput : Formula 6 := (.conj (inAtom (SeedDescent.room M D) X) ((test .atom).accepts M D X P))
def atomicCase : RowAt .form (cons (.numeral 0) X) atomicInput := by
  have h := given .form (cons (.numeral 0) X) atomicInput
  have z := previous .form (cons (.numeral 0) X) atomicInput
  exact obtainRow (k := .atom) (x := X) z.conjRight h.conjLeft h.conjRight

def negativeInput : Formula 6 := (.conj (inForm (SeedDescent.room M D) X) ((test .form).accepts M D X P))
def negativeCase : RowAt .form (cons (.numeral 1) X) negativeInput := by
  have h := given .form (cons (.numeral 1) X) negativeInput
  have z := previous .form (cons (.numeral 1) X) negativeInput
  exact unary (inputs h.conjLeft) (formProof (fst M) D z.conjLeft) 8
    (.impIntro (NumericOnly.neg (.logical (.premise .zero)))) (SeedDenotation.negEq X D) (obtainRow (k := .form) z.conjRight h.conjLeft z.conjLeft)

def bothAtInput : Formula 6 := (.conj (inForm (SeedDescent.room M D) X) (.conj (inForm (SeedDescent.room M D) Y)
      (.conj ((test .form).accepts M D X P) ((test .form).accepts M D Y Q))))
def bothAtCase : RowAt .form (split (.numeral 2) X Y) bothAtInput := by
  have h := given .form (split (.numeral 2) X Y) bothAtInput
  have z := previous .form (split (.numeral 2) X Y) bothAtInput
  exact bothRow (inputs h.conjLeft) (formProof (fst M) D z.conjLeft)
    (formProof (fst M) D z.conjRight.conjLeft) (SeedDenotation.andEq X Y D)
    (obtainRow (k := .form) z.conjRight.conjRight.conjLeft h.conjLeft z.conjLeft)
    (obtainRow (k := .form) z.conjRight.conjRight.conjRight h.conjLeft z.conjRight.conjLeft)

def existsAtInput : Formula 6 := (.conj (inForm (SeedDescent.room M (.unary .succ D)) X) ((test .form).accepts M (.unary .succ D) X P))
def existsAtCase : RowAt .form (cons (.numeral 3) X) existsAtInput := by
  have h := given .form (cons (.numeral 3) X) existsAtInput
  have z := previous .form (cons (.numeral 3) X) existsAtInput
  exact unary (inputs h.conjLeft) (formProof (fst M) (.unary .succ D) z.conjLeft) 11
    (.impIntro (NumericOnly.bind (.logical (.premise .zero)))) (SeedDenotation.exEq X D) (obtainRow (k := .form) z.conjRight h.conjLeft z.conjLeft)

end ScanRule
end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
