import TimeTravelZF.CertificatePolicyBootRows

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

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan
variable {M : Model} {p data : Term n}

variable {src : Row n} {labels extra u : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → packedSite
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → sourceSite
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.baseCode)
open Frozen (contents)
variable {tab pc x w₀ ctx shelf tape aux : Term n} {scanner : Program 3}

open Arithmetic.Certificate.Parameter.Gates (choose)

def bootLabels (gt : 3 < slot.arity) (pol : Program 3)
    (ok : Procedure slot Δ (accepted k g)) :
    Procedure slot Δ (.eq (initial k pol g) (tagCode g)) := by
  let f : Fin 1 → Term n := Fin.cases g Fin.elim0
  have e := ArithmeticRow.evalUnary (Δ := Δ) f (tagCode (.var 0))
  simp only [tagCode,parcel,fst,snd,Term.subst_unary,Term.subst] at e
  have q := Arithmetic.Certificate.Parameter.Gates.selection (.refl (.app (Restart.check k) f)) e (.refl (.app (Labels.baseCode k pol) f))
  exact .impElim (.conjLeft (choose gt q)) ok

def recoverRows (room : LoadRoom k slot) (M : Model) (pol : Program 3) (extra : Term n)
    (h : Procedure slot Δ (available k (History.header (M.input k p)) src labels)) :
    Procedure slot Δ (Restart.charged M k p src labels extra pol) := by
  let data := Travel.pair (Generate.encode src) (Travel.pair labels extra)
  have r := bootRows room M pol extra h
  have tag := bootLabels room.wide pol r.conjRight.conjLeft
  exact join room.wide (join room.wide r.conjLeft
    (.chainEq room.wide tag r.conjRight.conjRight.conjLeft))
    (join room.wide (recoverTree room.toSeedRoom M p data) r.conjRight.conjRight.conjRight)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
