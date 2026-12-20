import TimeTravelZF.CertificateSiteBridge
import TimeTravelZF.CertificateUnaryBinding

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
set_option maxHeartbeats 4000000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites

namespace compiled

def sites {q : Program 1} (room : SiteRoom slot) (σ : Slots n m) (r : compiled slot Δ x q)
    (l : Term m) (hl : termPeak (siteIndex l) < slot.arity)
    (ht : termPeak (siteInput l) < slot.arity) :
    Proof Δ (.eq (JournalCode.sites σ x l) (slot.form σ (oldSites q l))) :=
  compare σ (verify room.toEntryRoom (inspectSite room r)) (siteIndex l) (siteInput l) hl ht room.wide

def credit (slot : Slot n) (σ : Fin m → Term n) {q : Program 1}
    (r : compiled slot Δ x q) (t : Term m) :
    Proof Δ (.eq (appCode .one x (cons (slot.expr σ t) .zero)) (slot.expr σ (.unary q t))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode r (.refl _)))

end compiled

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
