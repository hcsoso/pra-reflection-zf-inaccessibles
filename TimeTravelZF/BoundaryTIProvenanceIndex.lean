import TimeTravelZF.BoundaryTISeedTruth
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
/-- Read a negative index back as an occurrence, preserving its offset
even if both branches of a conjunction have the same syntax. -/
theorem invert {B : Signed.Formula} (p : Occurs T i B)
    (h : (Answers.table B)[j]? = some ⟨false,A⟩) :
    ∃ r, i+j = r+1 ∧ Occurs T r A := by
  induction B generalizing i j with
  | atom a =>
    rw [Answers.table] at h
    match j with
    | 0 => cases h
    | 1 => cases h; exact ⟨i,rfl,p⟩
    | j+2 => simp at h
  | neg B ih =>
    rw [Answers.table] at h
    match j with
    | 0 => cases h
    | 1 => cases h; exact ⟨i,rfl,p⟩
    | j+2 =>
      obtain ⟨r,e,q⟩ := ih (j := j) p.neg h
      exact ⟨r,by omega,q⟩
  | ex B ih =>
    rw [Answers.table] at h
    match j with
    | 0 => cases h
    | 1 => cases h; exact ⟨i,rfl,p⟩
    | j+2 =>
      obtain ⟨r,e,q⟩ := ih (j := j) p.ex h
      exact ⟨r,by omega,q⟩
  | conj B C ih jh =>
    rw [Answers.table] at h
    match j with
    | 0 => cases h
    | 1 => cases h; exact ⟨i,rfl,p⟩
    | j+2 =>
      change (Answers.table B ++ Answers.table C)[j]? = _ at h
      by_cases b : j < (Answers.table B).length
      · rw [List.getElem?_append_left b] at h
        obtain ⟨r,e,q⟩ := ih p.left h
        exact ⟨r,by omega,q⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt b)] at h
        obtain ⟨r,e,q⟩ := jh p.right h
        exact ⟨r,by omega,q⟩

end TimeTravelZF.Inaccessible.Induction.Provenance
