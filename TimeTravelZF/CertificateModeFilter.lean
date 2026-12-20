import TimeTravelZF.CertificateOrdinaryGate

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000


open Inaccessible.Induction.Transfer.Funded (Model)
open Travel.Agreement Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
open Annotation (counter)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → serviceMode, small → smallMode
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming checkEq → checkPrior, inspect → inspectPrior
namespace Mode
variable {t q₀ : Term n} {q : Program 1}

def baseline : Model := ⟨.atom (.eq .zero .zero), []⟩
def tag (z : Term n) := Formula.eq (fst (frameOf z)) (.numeral 2)
def flag := ifOne (Inputs.Test.code (tag (.var 0 : Term 1))) (constNat 1 1) (.zero 1)
def choose (k : Nat) (q : Program 1) : Program 1 :=
  ifZero.apply₃ flag (legacyGate baseline k) q

def readTag (z : Term n) :
    Inputs.Test.Reflects (Fin.cases z Fin.elim0) (Inputs.Test.code (tag (.var 0 : Term 1))) (tag z) := by
  have e := Inputs.Test.correct (Fin.cases z Fin.elim0)
    (show QuantifierFree (tag (.var 0 : Term 1)) from .eq _ _)
  simp only [tag,frameOf,fst,snd,Term.subst_unary,Formula.subst,numberSubst,Term.subst,Fin.cases_zero] at e
  exact e

def outside (h : Proof Δ (tag z).neg) : Proof Δ (.eq (.unary flag z) .zero) :=
  Orient.selectNo (.impIntro (.impElim (PRA.under _ h) ((readTag z).take (.logical (.premise .zero)))))
    (.equation (.zero _))

def inside (h : Proof Δ (tag z)) : Proof Δ (.eq (.unary flag z) .one) :=
  Orient.selectYes ((readTag z).give h) (ArithmeticRow.numeral _ 1).raw

def readMode (h : Proof Δ (tag (address c))) :
    Proof Δ (.eq (serviceMode (receiver c)) (.numeral 2)) := by
  let pkt := fst (Cert.pointer c)
  have e := Proof.conjLeft (fieldsAt (Δ := Δ) (.refl (Links.target (noteAt pkt) (refAt pkt))))
  have kind := (mapOne .leftCode e.symmEq).eqTrans h
  have base : Proof Δ (.eq (Travel.pair .zero .zero) .zero) :=
    (PairRange.low (withinSelf .zero)).eqTrans
      ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
  have a := (PairRange.diagonal (Δ := Δ) .zero).eqTrans (mapOne .succ base)
  have head := (mapOne .pred kind).eqTrans ((predSucc .one).eqTrans a.symmEq)
  exact (smallMode (t := receiver c) ((mapOne .leftCode head).eqTrans (pairFields.left _ _))).eqTrans kind

def allowTwo (k : Nat) (h : Proof Δ (tag (address c))) :
    Proof Δ (receiverAllowed k (Cert.pointer c)) := by
  have mode := readMode h
  exact .conjIntro
    (.impIntro (.impIntro (.absurd (.impElim (Travel.Anchor.distinct 2 3 (by decide))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))
    (.impIntro (.impIntro (.absurd (.impElim (Travel.Anchor.distinct 2 5 (by decide))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))

end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
