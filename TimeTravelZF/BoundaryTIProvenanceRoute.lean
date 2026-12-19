import TimeTravelZF.BoundaryTIProvenanceIndex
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
variable {R : Formula n}

def branch {U V : Formula n} (left : Proof Δ (.imp U R))
    (right : Proof Δ (.imp V R)) : Proof Δ (.imp (.imp U.neg V) R) := by
  refine .impIntro (.impElim (.peirce (B := .falsum)) (.impIntro ?_))
  refine .impElim (PRA.under _ (PRA.under _ right))
    (.impElim (.logical (.premise (.succ .zero))) (.impIntro ?_))
  exact .impElim (.logical (.premise (.succ .zero)))
    (.impElim (PRA.under _ (PRA.under _ (PRA.under _ left))) (.logical (.premise .zero)))

def scanRows (es : List Answers.Entry) (d : Nat)
    (use : ∀ j e, es[j]? = some e →
      Proof Δ (.imp (.conj (.eq (key z) (.numeral (d+j))) (condition z e)) R)) :
    Proof Δ (.imp (Answers.lookup (key z) (condition z) d es) R) := by
  match es with
  | [] => exact .impIntro (.absurd (.logical (.premise .zero)))
  | e :: es =>
    refine branch (use 0 e rfl) (scanRows es (d+1) ?_)
    intro j b hit
    rw [show d+1+j = d+(j+1) by omega]
    exact use (j+1) b hit
termination_by structural es

theorem indexOf (entry : (Answers.table T)[j]? = some ⟨false,A⟩) :
    j = j.pred+1 ∧ Occurs T j.pred A := by
  obtain ⟨i,e,p⟩ := invert (NumericBridge.Position.root T) entry
  rw [Nat.zero_add] at e
  rw [e]
  exact ⟨rfl,p⟩

def route (old : Proof Δ (intact test T g)) (hit : Proof Δ (mem g z))
    (legacy : Proof (prior test z :: Δ) R)
    (service : ∀ i A, Occurs T i A →
      Proof (Formula.conj (.eq (key z) (.numeral (10+(i+1)))) (claim A z) :: Δ) R) :
    Proof Δ R := by
  have h := Stored.get old hit
  rw [atRow] at h
  refine .impElim (branch (.impIntro legacy) (scanRows (Answers.table T) 10 ?_)) h
  rintro j ⟨s,A⟩ entry
  cases s with
  | true => exact .impIntro (.absurd (.conjRight (.logical (.premise .zero))))
  | false =>
    have v := indexOf entry
    have proof := service j.pred A v.2
    rw [← v.1] at proof
    exact .impIntro proof

end TimeTravelZF.Inaccessible.Induction.Provenance
