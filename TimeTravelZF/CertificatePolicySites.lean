import TimeTravelZF.CertificatePolicyVerify

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open PathCode (binary)
open ScannerCode (fixedP)
open Parameter (composition recOk)
variable {n m : Nat} {Δ : List (Formula n)} {w x y z g : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
def sites (σ : Pattern.Slots n m) (g : Term n) (l : Term m) :=
  compare σ (verify (FamilyCode.inspectCode g)) (TreeScan.Travel.size l) (TreeScan.Travel.pair l .zero)

def sitesOk {σ : Pattern.Slots n m} (v : Pattern.Valid Δ w σ)
    (h : Proof Δ (symbolOk .one g)) (l : Term m) :
    Proof Δ (well w (sites σ g l)) :=
  compareOk v (verifyOk (FamilyCode.inspectOk h)) (TreeScan.Travel.size l) (TreeScan.Travel.pair l .zero)

theorem sitesEval {ρ : Fin n → Nat} {test : Program 1}
    (h : Pattern.eval ρ g = program test) (σ : Pattern.Slots n m) (l : Term m) :
    Pattern.eval ρ (sites σ g l) = Pattern.eval ρ (Pattern.form σ (oldSites test l)) :=
  compareEq (verifyEq (FamilyCode.inspectEval h)) σ (TreeScan.Travel.size l) (TreeScan.Travel.pair l .zero)

end TimeTravelZF.Arithmetic.Certificate.JournalCode
