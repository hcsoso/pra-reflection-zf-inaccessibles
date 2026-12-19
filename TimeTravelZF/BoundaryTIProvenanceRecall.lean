import TimeTravelZF.BoundaryTIProvenanceRoute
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}

def unpack {R : Formula n} (h : Proof Δ (claim A z))
    (run : Proof (evidence A (rise (rise z)) (.var 1) (.var 0) ::
      (Δ.map Formula.weaken).map Formula.weaken) R.weaken.weaken) :
    Proof Δ R := by
  refine .exElim h (.exElim (.logical (.premise .zero)) ?_)
  exact .impElim (PRA.under _ (PRA.under _ (.impIntro run))) (.logical (.premise .zero))

def resumeAt (pos : Occurs T i A)
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c))
    (deep : Proof Δ (Deep.ok c))
    (same : Proof Δ (compatible f (sourceF z)))
    (link : Proof Δ (agreement u (frameOf z) f (sourceF z)))
    (h : Proof Δ (evidence A z w t)) :
    Proof Δ (Tower.offer T G .zero u f x c w Signed.Term.var (vector A.arity t) i A) := by
  let check : Tower.Checked Δ G u f x c w Signed.Term.var A :=
    ⟨tree,deep,link.eqTrans (.conjLeft (.conjRight h)),Links.join same (.conjLeft h)⟩
  have facts := Proof.conjRight (Proof.conjRight h)
  have front := Tower.locate check (decode (.conjLeft facts)) (.conjRight facts)
  have len (j : Nat) (v : Term n) : (vector j v).length = j := by
    induction j generalizing v <;> simp [vector, *]
  exact .impElim (Tower.plan A pos (by rw [len]; exact Nat.le_refl _) check (Stored.empty _)) front

end TimeTravelZF.Inaccessible.Induction.Provenance
