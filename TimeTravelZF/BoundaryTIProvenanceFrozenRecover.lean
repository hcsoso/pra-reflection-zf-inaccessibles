import TimeTravelZF.BoundaryTIProvenanceFrozenGate
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
namespace Frozen
variable {P : Formula 1} {base : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Cert.Vault.Special.Mixed (guarded selectLive selectZero extract)
variable {extra : Program 1}

def recoverRow (mask : Proof Δ (guardedBy z base))
    (ok : Proof Δ (prior (broaden test extra) z)) :
    Proof Δ (allowed test z base) := by
  refine .impIntro ?_
  have lateRow := missed (PRA.under (prior test z).neg ok) (.logical (.premise .zero))
  exact .impElim (.impElim (PRA.under _ mask) (.conjLeft lateRow)) (.conjLeft (.conjRight lateRow))

def recover (mask : Proof Δ (filteredAt base g))
    (sites : Proof Δ (oldSites (broaden test extra) g)) : Proof Δ (scan test base g) := by
  refine Entries.build (.impIntro ?_)
  exact (reflects _ _ _).give (recoverRow
    ((filterEq _ _).take (Entries.get (PRA.under _ mask) (Inputs.available assumeEq)))
    (Entries.get (PRA.under _ sites) (Inputs.available assumeEq)))

def restoreInPRA (test extra : Program 1) (T : Signed.Formula) :
    Proof [] (Formula.close 2
      (.imp (intact test T (.var 0)) (.imp (solvent test (.var 0))
      (.imp (filteredAt (.var 0) (.var 1)) (.imp (oldSites (broaden test extra) (.var 1))
        (.conj (intact test T (.var 1)) (solvent test (.var 1)))))))) :=
  Proof.close (.impIntro (.impIntro (.impIntro (.impIntro
    (preserve (recover (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))))))))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
