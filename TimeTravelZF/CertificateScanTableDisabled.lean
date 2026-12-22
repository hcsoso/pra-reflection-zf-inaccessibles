import TimeTravelZF.CertificateScanTableNarrow

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan Script.Scan
open Slot (compiled peak termPeak formulaPeak)
open ScannerCode (fixedP)
variable {n m : Nat} {Δ : List (Formula n)} {S T : Slot n}
variable {p q : Program 3} {z : Term n}
set_option maxHeartbeats 170000
set_option pp.maxSteps 310

open Template (pairMove)
open Pattern (Slots)
variable {x g : Term m}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming restriction → restrictionOf
open Inaccessible.Induction.Provenance

def disabledEq (σ : Slots n m) (u : Term m)
    (s : DirectFits S (Slot.registerNode u) (Slot.registerContext u))
    (t : DirectFits T (Slot.registerNode u) (Slot.registerContext u))
    (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.form σ (Frozen.Registers.disabled p u))
      (T.form σ (Frozen.Registers.disabled q u))) := by
  have rule (a : Program 3) (h : peak a < S.arity) (k : peak a < T.arity) :=
    enabledEq (a := a) (b := a) (p := p) (q := q) σ s.tests t.tests ((S.unaffected a h).symmEq.eqTrans (T.unaffected a k)) e
  exact sameConj σ (sameNot σ (restrictionEq σ s t e))
    (sameConj σ (sameNot σ (rule cutRule s.cut t.cut))
      (sameConj σ (sameNot σ (rule unpackRule s.unpack t.unpack))
        (sameNot σ (rule witnessRule s.witness t.witness))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
