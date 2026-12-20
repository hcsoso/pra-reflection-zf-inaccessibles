import TimeTravelZF.CertificateEntryBridge

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Pattern (Slots)
open PathCode (binary unary)
open ScannerCode (fixedP)
variable {n m j : Nat} {Δ : List (Formula n)} {slot : Slot n}
variable {x y z b : Term n} {f g h p : Program m}
set_option maxHeartbeats 450000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
namespace compiled

structure SiteRoom (slot : Slot n) : Prop extends EntryRoom slot where
  first : peak FamilyCode.firstTest < slot.arity
  second : peak FamilyCode.secondTest < slot.arity

def inspectSite {q : Program 1} (room : SiteRoom slot) (r : compiled slot Δ x q) :
    compiled slot Δ (FamilyCode.inspectCode x) (oldTest q) := by
  have gt := room.wide
  have branch := fixed (Δ := Δ) (slot := slot) .ifZero
    (Nat.lt_of_lt_of_le (by decide : peak .ifZero < 4) gt)
  have out := three gt branch (fixed FamilyCode.firstTest room.first)
    (three gt branch (fixed FamilyCode.secondTest room.second) (fixed (.zero 2) (by change 0 < slot.arity; omega))
      (one gt r (fixed (.proj (n := 2) 0) (by change 0 < slot.arity; omega))))
    (fixed (constNat 2 1) (Nat.lt_of_lt_of_le (by decide : peak (constNat 2 1) < 4) gt))
  exact out

def siteIndex (l : Term m) := TreeScan.Travel.size l
def siteInput (l : Term m) := TreeScan.Travel.pair l .zero

def compare {q : Program 2} (σ : Slots n m) (r : compiled slot Δ x q)
    (l t : Term m) (hl : termPeak l < slot.arity) (ht : termPeak t < slot.arity)
    (gt : 3 < slot.arity) :
    Proof Δ (.eq (JournalCode.compare σ x l t)
      (slot.form σ (.eq (.binary q l t) .zero))) := by
  let args : Fin 2 → Term m := Fin.cases l (Fin.cases t Fin.elim0)
  have e (i : Fin 2) : Proof Δ (.eq (Pattern.expr (σ 0) (args i)) (slot.expr (σ 0) (args i))) := by
    apply slot.staticTerm
    cases i using Fin.cases with
    | zero => exact hl
    | succ j =>
      cases j using Fin.cases with
      | zero => exact ht
      | succ j => exact Fin.elim0 j
  have out := Template.pairMove (Δ := Δ) 1 (application (σ := σ 0) (v := args) r e)
    (slot.staticTerm (σ 0) .zero (by change 0 < slot.arity; omega))
  exact out

end compiled

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
