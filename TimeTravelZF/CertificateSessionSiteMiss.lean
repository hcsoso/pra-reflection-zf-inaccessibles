import TimeTravelZF.CertificateSessionServiceWrite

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


namespace Screen
open Frozen (late signs)
open Script.Scan
variable {p : Program 1}

/-- A missed ordinary test forces both the provenance guard and the sign
conditions. No semantic property of the two variable programs is used. -/
def missed (gt : 3 < slot.arity) (k : Nat) (q p : Program 1) (z : Term n)
    (saved : Procedure slot Δ (prior (site k q p) z))
    (miss : Procedure slot Δ (prior (ordinary k q) z).neg) :
    Procedure slot Δ (extraRow z) := by
  let A := extraRow z
  let B := prior (site k q p) z
  let C := prior (ordinary k q) z
  have fallback : Procedure slot Δ (.imp A.neg (.imp B C)) := by
    have no : Procedure slot (B :: A.neg :: Δ) A.neg := .logical (.premise (.succ .zero))
    exact .impIntro (.impIntro (.chainEq gt (.symm gt (regular gt k q p no)) (.logical (.premise .zero))))
  have rule : ArithmeticRow Δ (.imp (.imp A.neg (.imp B C)) (.imp B (.imp C.neg A))) := by
    refine .impIntro (.impIntro (.impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_)))))
    exact .impElim (.logical (.premise (.succ .zero)))
      (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise .zero)))
        (.logical (.premise (.succ (.succ .zero)))))
  exact (((Procedure.small gt rule).impElim fallback).impElim saved).impElim miss

def rawPrior (gt : 3 < slot.arity) (k : Nat) (q p : Program 1) (z : Term n)
    (saved : Procedure slot Δ (prior (site k q p) z))
    (miss : Procedure slot Δ (prior (ordinary k q) z).neg) :
    Procedure slot Δ (.conj (late z) (.conj (signs (sourceF z)) (prior p z))) := by
  have h := missed gt k q p z saved miss
  have eq := sameTest gt (onBranch gt (numericalRead gt z) p (ordinary k q) h)
  exact join gt h.conjLeft (join gt h.conjRight (.chainEq gt (.symm gt eq) saved))

def addressZero (gt : 3 < slot.arity) (q : Program 1) (z : Term n)
    (no : Procedure slot Δ (prior q z).neg) :
    Procedure slot Δ (.eq (Frozen.addressOf z) .zero) := by
  let A := Formula.eq (Frozen.addressOf z) .zero
  let B := prior q z
  have skip : Procedure slot Δ (.imp A.neg B) :=
    .impIntro (.chainEq gt (.small gt (Entries.testEval q z))
      (Entries.bypass gt _ _ (.logical (.premise .zero))))
  have rule : ArithmeticRow Δ (.imp (.imp A.neg B) (.imp B.neg A)) :=
    .impIntro (.impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd
      (.impElim (.logical (.premise (.succ .zero)))
        (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero))))))))
  exact ((Procedure.small gt rule).impElim skip).impElim no

def location (gt : 3 < slot.arity) (k : Nat) (q p : Program 1) (z base : Term n)
    (saved : Procedure slot Δ (prior (site k q p) z))
    (miss : Procedure slot Δ (prior (ordinary k q) z).neg)
    (guard : Procedure slot Δ (Frozen.guardedBy z base)) :
    Procedure slot Δ (Travel.mem base z) :=
  (guard.impElim (addressZero gt _ z miss)).impElim (missed gt k q p z saved miss).conjLeft

end Screen
end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded