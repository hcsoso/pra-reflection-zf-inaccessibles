import TimeTravelZF.CertificatePolicyLabels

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

def relocate (room : LoadRoom k slot) (pol : Program 3) (aux : Term n)
    (ready : Procedure slot Δ (available k (History.header (M.input k p)) src labels))
    (site : Procedure slot Δ (sourceSite M k scanner p tab pc x w₀ ctx src)) (g : Term n) :
    let a := Travel.pair p (contents src labels g aux)
    Procedure slot Δ (packedSite M k scanner a tab pc x w₀ ctx
      (Restart.now k pol (Packed.input M k a) .zero)) := by
  have gt := room.wide
  have same := (bootRows room M pol (Travel.pair g aux) ready).conjLeft
  have board := same.conjRight.conjLeft
  have ctl := Procedure.unary gt .rightCode (.unary gt .rightCode (.unary gt .rightCode board))
  have first := same.conjRight.conjRight.conjRight
  have second := first.conjRight.conjRight.conjRight
  have grade := second.conjRight.conjRight.conjRight.conjLeft
  have entry := site.conjRight.conjLeft
  have paid := site.conjRight.conjRight
  have live := paid.conjRight
  have valid := live.conjRight
  have cost := recoverFuel (Δ := Δ) room.toSeedRoom M p (contents src labels g aux)
  exact join gt site.conjLeft
    (join gt (join gt (.chainEq gt (.unary gt .rightCode ctl) entry.conjLeft)
      (.bound gt (.symm gt (.unary gt .leftCode ctl)) (.small gt (.refl _)) entry.conjRight))
    (join gt (.bound gt (.symm gt cost) (.small gt (.refl _)) paid.conjLeft)
    (join gt (.bound gt (.symm gt (.unary gt (Machine.width k) board))
      (.small gt (.refl _)) live.conjLeft)
    (join gt valid.conjLeft
    (join gt (.bound gt (.symm gt grade) (.small gt (.refl _)) valid.conjRight.conjLeft)
      valid.conjRight.conjRight)))))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
