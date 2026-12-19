import TimeTravelZF.BoundaryTIProvenanceTravel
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
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}

def moving (k : Nat) (N table p b g u f x c a l : Term n) :=
  transit ⟨k,N,table,p,b,g,size g⟩ u f x c a l

set_option maxHeartbeats 1600000 in
theorem subMoving (σ : Fin n → Term m) (k : Nat) (N table p b g u f x c a l : Term n) :
    (moving k N table p b g u f x c a l).subst σ =
      moving k (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (g.subst σ)
        (u.subst σ) (f.subst σ) (x.subst σ) (c.subst σ) (a.subst σ) (l.subst σ) := by
  unfold moving transit
  simp only
  subst_formulas Tower.destination Nested.archived Travel.size

variable {tab P V : Term n}

def relabel (ep : Proof Δ (.eq p P)) (eb : Proof Δ (.eq b V))
    (h : Proof Δ (moving k N tab p b g u f x c a l)) :
    Proof Δ (moving k N tab P V g u f x c a l) := by
  let L := moving k (rise N) (rise tab) (.var 0) (rise b) (rise g) (rise u) (rise f)
    (rise x) (rise c) (rise a) (rise l)
  let B := moving k (rise N) (rise tab) (rise P) (.var 0) (rise g) (rise u) (rise f)
    (rise x) (rise c) (rise a) (rise l)
  have le (v : Term n) : L.instantiate v = moving k N tab v b g u f x c a l := by
    simp only [L,Formula.instantiate,subMoving,dropRise]; rfl
  have be (v : Term n) : B.instantiate v = moving k N tab P v g u f x c a l := by
    simp only [B,Formula.instantiate,subMoving,dropRise]; rfl
  rw [← le p] at h
  have v := Proof.replace L ep h
  rw [le,← be b] at v
  rw [← be V]
  exact .replace B eb v

end TimeTravelZF.Inaccessible.Induction.Provenance
