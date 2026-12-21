import TimeTravelZF.CertificateAdmissionSite

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open AnswerCode.Route.Compiler (permitted)
open SourceProgram.Checked.NumeralOrder (boundOk)
open SourceProgram.Checked.RankRead (grade charge)
open SourceProgram (value valueOk)
variable {i m f : Term 2}

open Inaccessible.Induction.NumericBridge.Tower (Site PairData)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (issuedRow issuedKey)
namespace Issue
variable {k : Nat}

def record (k : Nat) : Term 10 :=
  let G : Site 10 := ⟨k,.var 0,.zero,.zero,.zero,.zero,.zero⟩
  let D : PairData 10 := ⟨.var 1,.var 2,.var 3,.var 4,.var 5⟩
  issuedRow G D (.var 6) (.var 7) (.var 8) (.var 9)

def readSource (k : Nat) : Proof (n := 10) [] (.eq (sourceF (record k)) (.var 8)) :=
  Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.source
    ⟨k,.var 0,.zero,.zero,.zero,.zero,.zero⟩ ⟨.var 1,.var 2,.var 3,.var 4,.var 5⟩
    (.var 6) (.var 7) (.var 8) (.var 9)

def readKey (k : Nat) : Proof (n := 10) [] (.eq (Provenance.key (record k)) (issuedKey (.var 9))) :=
  Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.key
    ⟨k,.var 0,.zero,.zero,.zero,.zero,.zero⟩ ⟨.var 1,.var 2,.var 3,.var 4,.var 5⟩
    (.var 6) (.var 7) (.var 8) (.var 9)

def readBalance (k : Nat) : Proof (n := 10) [] (.eq (pageBalance (record k)) (fuel (.var 3))) :=
  Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.balance
    ⟨k,.var 0,.zero,.zero,.zero,.zero,.zero⟩ ⟨.var 1,.var 2,.var 3,.var 4,.var 5⟩
    (.var 6) (.var 7) (.var 8) (.var 9)

def readLate (k : Nat) : Proof [] (Frozen.late (record k)) := by
  have e := (readKey k).eqTrans ((addSucc (.numeral 10) (.var 9)).eqTrans
    (succAdd (.numeral 10) (.var 9)).symmEq)
  exact TreeScan.fitOfGap e.symmEq

def room : Formula 10 := lower (fuel (.var 3)) (required (.var 8))
def signs : Formula 10 := Frozen.signs (.var 8)
def readPrice (k : Nat) : Proof [] (.imp room (.imp signs (Frozen.priced (record k)))) := by
  have e := readSource k
  have v : Proof [signs,room] (Archive.Links.compatible (sourceF (record k)) (.var 8)) :=
    .conjIntro (mapOne _ (PRA.under _ (PRA.under _ e))) (mapOne gradeCode (PRA.under _ (PRA.under _ e)))
  exact .impIntro (.impIntro (.conjIntro
    (TreeScan.replaceBound (PRA.under _ (PRA.under _ (readBalance k).symmEq))
      (mapOne .succ v.conjRight.symmEq) (.logical (.premise (.succ .zero))))
    (Frozen.passShape v (.logical (.premise .zero)))))
end Issue

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
