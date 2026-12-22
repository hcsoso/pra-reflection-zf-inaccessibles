import TimeTravelZF.CertificateDestinationRowSub
import TimeTravelZF.CertificateSessionMinimumRootSlots

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
namespace SeedInput

open Loaded.ArithmeticSeed (Base)

def mapBase (ρ : Fin n → Term m) (B : Base n) : Base m :=
  ⟨B.log.subst ρ,B.shelf.subst ρ,B.ctx.subst ρ,B.xs.subst ρ,B.cs.subst ρ⟩

theorem readSub (ρ : Fin n → Term m) (g : Term n) (y : Term 1) :
    (Loaded.read g y).subst ρ = Loaded.read (g.subst ρ) y := by
  induction y with
  | var i => exact Fin.cases rfl (fun j => Fin.elim0 j) i
  | app f v ih =>
    simp only [Loaded.read,Term.subst] at *
    rw [funext ih]

theorem priorSub (ρ : Fin n → Term m) (k : Nat) (g : Term n) :
    mapBase ρ (prior k g) = prior k (g.subst ρ) := by
  cases k <;> simp only [mapBase,prior,Loaded.ArithmeticSeed.blank,readSub,Term.subst_zero]

theorem extrasSub (ρ : Fin n → Term m) (a : Term n) (B : Base n) :
    (fun i => (extras a B i).subst ρ) = extras (a.subst ρ) (mapBase ρ B) := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))))) i
  · exact Term.subst_unary _ _ _
  all_goals rfl

set_option pp.maxSteps 100
theorem appendSub (ρ : Fin n → Term m) (B : Base n) (k : Nat) (g f : Term n) :
    mapBase ρ (B.append k g f) = (mapBase ρ B).append k (g.subst ρ) (f.subst ρ) := by
  simp only [mapBase,Loaded.ArithmeticSeed.Base.append,Loaded.entryAt,Loaded.stamp,Loaded.tickAt,
    Loaded.keyAtRoot,Loaded.marker,Loaded.priorBoard,Inaccessible.Deduction.Permanent.Series.handle,
    Inaccessible.Deduction.Permanent.Series.body,Inaccessible.Deduction.Permanent.Series.stage]
  (subst_history_rows Inaccessible.Deduction.Permanent.afterBirth Inaccessible.Deduction.Target.savedPage
    Inaccessible.Deduction.Permanent.roofLabel Inaccessible.Deduction.Permanent.Series.flag Loaded.logged Loaded.entryAt Loaded.keyAtRoot Loaded.tickAt
    TreeScan.Travel.snoc TreeScan.push TreeScan.Travel.Exit.neg TreeScan.Travel.Reindex.emptyFrame)
  simp only [Inaccessible.Deduction.Permanent.Series.stage]
  subst_history_rows Loaded.pointer Loaded.denialTree
    Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Initial.token
    Inaccessible.Deduction.Permanent.afterBirth Inaccessible.Deduction.Target.savedPage
    Inaccessible.Deduction.Permanent.roofLabel Inaccessible.Deduction.Permanent.Series.flag

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
