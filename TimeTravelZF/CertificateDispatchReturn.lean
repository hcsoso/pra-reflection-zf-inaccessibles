import TimeTravelZF.CertificateDispatchProof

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

theorem subRebuilt (σ : Fin n → Term m) (w f x c : Term n) :
    (rebuilt w f x c).subst σ = rebuilt (w.subst σ) (f.subst σ) (x.subst σ) (c.subst σ) := by
  subst_formulas rebuilt

theorem dispatchSub (f : Program 1) :
    (dispatchFormula k).subst (rehead k f) = dispatchAt k f := by
  let s := baseState
  let a := Frozen.rowArgs (Term.var (n := 29) 21) (.var 0) (.var 1) (.var 20)
    (.var 27) (.var 17) (.var 18) (.var 10) (.var 19) s.frame
    (twin (Exit.neg s.body) s.body) (twin s.payload s.argument)
    (twin (rebuilt s.frame s.body s.payload s.receiverTree) s.argumentTree)
  change (FamilyCode.right (Dynamic.rows (.zero 1) (.zero 3) k a)).subst (rehead k f) = _
  rw [Dynamic.subR,Dynamic.subRows]
  unfold a
  rw [Dynamic.rowSub]
  simp only [twin,TreeScan.push,Exit.neg,Term.subst_binary,Term.subst_zero,Inaccessible.Induction.RenameForms.subNum,subRebuilt]
  unfold dispatchAt headerOf
  rw [← contextRehead]
  rfl

def returnAtReceiver (rest fallback : Program 3) (orig : Term 29)
    (permit : z.conclusionAt k P.guarded (receiverOK k)) :
    z.conclusionAt k P.guarded (z.initialReturn k P.guarded rest fallback orig) := by
  have h : z.conclusionAt k P.guarded (dispatchFormula k) :=
    HistoryRow.apply (z.dispatchCompiled k P) permit
  apply z.returnFromArchive k P rest fallback orig
  rw [← dispatchSub]
  exact z.installHeader k P.guarded h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
