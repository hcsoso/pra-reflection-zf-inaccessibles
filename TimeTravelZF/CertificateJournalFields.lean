import TimeTravelZF.CertificateJournalFile

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program Stopping PRLogic
open Inaccessible.Induction.Transfer
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate

def assembleFields (k : Nat) (root gate scanner : Term 2) : Fields :=
  let slots := Layout.slotsFor k (Fields.mk root gate .zero).input
  ⟨root,gate,JournalCode.journal slots k scanner (Layout.symbol k)⟩

def Matches (k : Nat) (z : Fields) :=
  ∀ (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m),
    z.Exact k m (Funded.model A ok) ok (Volume.controller k A ok)
      (legacyGate (Funded.model A ok) k)

theorem exactFields (k : Nat) : ∃ z : Fields, Matches k z := by
  obtain ⟨root,hr⟩ := rootSymbols
  obtain ⟨gate,hg⟩ := Catalogue.gateSymbols
  obtain ⟨scanner,hs⟩ := controllerSymbols k
  refine ⟨assembleFields k (root k) (gate k) scanner,?_⟩
  intro m A ok
  refine ⟨hr k m A ok,hg k m A ok,?_⟩
  exact JournalCode.journalEq (hs m A ok) (Layout.symbolEval k m (Funded.model A ok))
    (Layout.slotsFor k (Fields.mk (root k) (gate k) .zero).input)

end TimeTravelZF.Arithmetic.Certificate.Uniform
