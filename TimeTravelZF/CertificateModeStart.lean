import TimeTravelZF.CertificateModePermission

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000

open TreeScan TreeScan.Travel TreeScan.Travel.Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (rebuilt twin denialOk)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming empty → seedEmpty, insert → seedInsert
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested (data leaf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open Template (HistoryRow Row)

def composeAt {A B C : Formula 29}
    (h : z.conclusionAt k P.guarded (.imp A B))
    (j : z.conclusionAt k P.guarded (.imp B C)) :
    z.conclusionAt k P.guarded (.imp A C) := by
  have t : z.conclusionAt k P.guarded (.imp (.imp A B) (.imp (.imp B C) (.imp A C))) :=
    z.runFrame k P (.impIntro (.impIntro (.impIntro
      (.impElim (.logical (.premise (.succ .zero))) (.impElim
        (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))))))
  exact HistoryRow.apply (HistoryRow.apply t h) j

theorem receiverSub (f : Program 1) :
    (receiverOK k).subst (rehead k f) = receiverOK k := by
  have sub {n m : Nat} (σ : Fin n → Term m) (c : Term n) :
      (receiverAllowed k (Cert.pointer c)).subst σ = receiverAllowed k (Cert.pointer (c.subst σ)) := by
    (subst_formulas TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill.allowed Cert.pointer)
  unfold receiverOK
  rw [sub]
  rfl

def selectedDispatch (q : Program 1) :
    z.conclusionAt k P.guarded
      (.imp (selectedReceiver k q) (dispatchAt k (z.cost k P.guarded))) := by
  have r := z.installHeader k P.guarded (z.dispatchCompiled k P)
  unfold inputHeader at r
  rw [Formula.subst,receiverSub,dispatchSub] at r
  exact z.composeAt k P (z.checkedReceiver k P q) r

def dispatchStart (rest fallback : Program 3) (orig : Term 29) :
    z.conclusionAt k P.guarded (.imp (dispatchAt k (z.cost k P.guarded))
      (z.initialReturn k P.guarded rest fallback orig)) := by
  let w := z.withJournal k P.guarded
  let L := Inaccessible.Induction.language k
  have r := (z.returnRule k P.guarded rest fallback orig).run (z.guardedFrame k P)
    (Template.Root.fields k width z.symbol) ((w.retained k).opened k)
  have a := HistoryRow.apply (Row.history r L) (z.preparedAt k P)
  have b := HistoryRow.apply a (Row.history (w.frameGrade k P.guarded) L)
  have c := HistoryRow.apply b (z.cargoHistory k P)
  exact HistoryRow.apply c (Row.history (w.frameSites k P.guarded) L)

def selectedStart (q : Program 1) (rest fallback : Program 3) (orig : Term 29) :
    z.conclusionAt k P.guarded (.imp (selectedReceiver k q)
      (z.initialReturn k P.guarded rest fallback orig)) :=
  z.composeAt k P (z.selectedDispatch k P q) (z.dispatchStart k P rest fallback orig)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
