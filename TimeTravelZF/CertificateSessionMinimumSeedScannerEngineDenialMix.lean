import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialRules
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

open SeedDescent.DepthFold.Contract (clause)
def update (b : Blueprint) (same less atomic negative bothAt existsAt : Term 6) : Blueprint :=
  ⟨b.variableAt,b.literal,b.successor,b.plus,b.times,same,less,atomic,negative,bothAt,existsAt⟩

def mix {c : Contract} {b : Blueprint} (old : c.Cases b) (aa ff : Check)
    (same less atomic negative bothAt existsAt : Term 6)
    (Hsame : Proof [] (clause (.conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 2)) (.conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 3))
      (.conj (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) aa (split (.numeral 0) (.var 2) (.var 3)) same))
    (Hless : Proof [] (clause (.conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 2)) (.conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 3))
      (.conj (c.term.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (c.term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) aa (split (.numeral 1) (.var 2) (.var 3)) less))
    (Hatomic : Proof [] (clause (.conj (inAtom (SeedDescent.room (.var 0) (.var 1)) (.var 2)) (aa.accepts (.var 0) (.var 1) (.var 2) (.var 4))) ff (cons (.numeral 0) (.var 2)) atomic))
    (Hnegative : Proof [] (clause (.conj (inForm (SeedDescent.room (.var 0) (.var 1)) (.var 2)) (ff.accepts (.var 0) (.var 1) (.var 2) (.var 4))) ff (cons (.numeral 1) (.var 2)) negative))
    (HbothAt : Proof [] (clause (.conj (inForm (SeedDescent.room (.var 0) (.var 1)) (.var 2)) (.conj (inForm (SeedDescent.room (.var 0) (.var 1)) (.var 3))
      (.conj (ff.accepts (.var 0) (.var 1) (.var 2) (.var 4)) (ff.accepts (.var 0) (.var 1) (.var 3) (.var 5))))) ff (split (.numeral 2) (.var 2) (.var 3)) bothAt))
    (HexistsAt : Proof [] (clause (.conj (inForm (SeedDescent.room (.var 0) (.unary .succ (.var 1))) (.var 2)) (ff.accepts (.var 0) (.unary .succ (.var 1)) (.var 2) (.var 4))) ff (cons (.numeral 3) (.var 2)) existsAt)) :
    Contract.Cases ⟨c.term,aa,ff⟩ (update b same less atomic negative bothAt existsAt) :=
  ⟨old.variableAt,old.literal,old.successor,old.plus,old.times,Hsame,Hless,Hatomic,Hnegative,HbothAt,HexistsAt⟩
end ScanRule
end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
