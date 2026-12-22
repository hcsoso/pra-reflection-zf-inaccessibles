import TimeTravelZF.CertificateSessionMinimumRootPolicy
import TimeTravelZF.CertificatePolicyRestore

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

open Transfer Restart.Cutoff.Guarded Dynamic.Session.Seed
open TreeScan.Travel.Reindex (emptyFrame compiledTable)
open Loaded (Journal.blanks)
open Loaded.ArithmeticSeed (baseAt)
set_option pp.maxSteps 30
set_option maxHeartbeats 3000000

def request (D : Dynamic.Session) (σ : Fin 29 → Term n) :=
  Dynamic.Session.Seed.ordinary D (σ 20) (Full.decodeAll σ).current (σ 17) (σ 27)
    (σ 11) (σ 12) (σ 10) (σ 18) (σ 13) (σ 19) (σ 14) (σ 15) (σ 16)

theorem requestSub (D : Dynamic.Session) (σ : Fin 29 → Term n) :
    (requirement D).subst σ = request D σ := by
  unfold requirement request Dynamic.Session.Seed.ordinary
  simp only [Formula.subst,Full.decodeAll,baseState]
  (subst_history_rows Dynamic.Session.Seed.ordinary)
  simp only [Inaccessible.Deduction.Permanent.Series.stage]
  (subst_history_rows Inaccessible.Deduction.Permanent.afterBirth Inaccessible.Deduction.Target.savedPage
    Inaccessible.Deduction.Permanent.roofLabel Inaccessible.Deduction.Permanent.Series.flag)
  rfl

def starting (D : Dynamic.Session) (k : Nat) (pol : Program 3)
    (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let a := Funded.term k T ok
  let M := Funded.model T ok
  let g := M.input k a
  let B := baseAt k T ok
  Dynamic.Session.Seed.ordinary D a (Mixed.now k pol g .zero)
    (Labels.initial k pol g) (compiledTable (M.program k) a)
    .zero (M.tree k a) B.log Journal.blanks emptyFrame B.shelf B.ctx B.xs B.cs

theorem requirementAt (D : Dynamic.Session) (k : Nat) (pol : Program 3)
    (T : Signed.Formula) (ok : T.arity ≤ m) :
    (requirement D).subst (atPolicy k pol T ok) = starting D k pol T ok := by
  rw [requestSub]
  rfl

theorem requirementFree (D : Dynamic.Session) : QuantifierFree (requirement D) := by
  unfold requirement Dynamic.Session.Seed.ordinary
  refine .conj (Restart.freeTest _ _ _ _) ?_
  repeat' constructor

def transfer (D : Dynamic.Session) (k : Nat) (pol pol' : Program 3)
    (T : Signed.Formula) (ok : T.arity ≤ m) {Γ : List (Formula (m+1))}
    (h : Proof Γ (starting D k pol T ok)) :
    Proof Γ ((requirement D).subst (atPolicy k pol' T ok)) :=
  TreeScan.Travel.Inputs.Annotation.transport (requirementFree D)
    (policyCongr k pol pol' T ok) ((requirementAt D k pol T ok).symm ▸ h)

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
