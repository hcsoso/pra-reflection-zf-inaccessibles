import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularBind
import TimeTravelZF.CertificateSessionMinimumMajorantRowsBuild
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan

open Service.Least (verified)
open Cert.Vault.Correspondence (agreement)
open Cert (pointer)
open NumericLift (rebuild castLink)
open Script.Scan TreeScan.Travel.Grid
open TreeScan.Library
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Arithmetic.Certificate.Majorant.Lift (Syntax Plan)
open Arithmetic.Certificate (term)
namespace RegularLift
variable {c d f h x y a u w z i j labels log bound : Term n}

attribute [local irreducible] Arithmetic.Certificate.term

variable {u₁ u₂ : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num} {z : Aux.F → Place n}

theorem pairDer
    (h₁ : Syntax u₁) (s₁ : Syntax (fun A => (u₁ A).substN (σ A)))
    (h₂ : Syntax u₂) (s₂ : Syntax (fun A => (u₂ A).substN (σ A)))
    (hz : Below (fun A => Place.cost (z A)))
    (left : Der (fun A => family k labels N table p b s log bound (u₁ A) (σ A) ((z A).side lhs)))
    (right : Der (fun A => family k labels N table p b s log bound (u₂ A) (σ A) ((z A).side rhs))) :
    Der (fun A => family k labels N table p b s log bound (.conj (u₁ A) (u₂ A)) (σ A) (z A)) := by
  unfold Place.cost at hz
  have src := pairBound (n := n) s₁ s₂
  have dst := pairBound (n := n) h₁ h₂
  have hu := Lift.rebuildSmall h₁ hz.second.first
    (Place.left hz.second.second.first) (Place.left hz.second.second.second)
  have hv := Lift.rebuildSmall h₂ hz.second.first
    (Place.right hz.second.second.first) (Place.right hz.second.second.second)
  let ρ (A : Aux.F) : Fin 20 → Term n :=
    (Fin.cases labels (Fin.cases N (Fin.cases table
    (Fin.cases p (Fin.cases b (Fin.cases s
    (Fin.cases log (Fin.cases bound (Fin.cases (z A).src
    (Fin.cases (z A).dst (Fin.cases (z A).val (Fin.cases (z A).cert
    (Fin.cases (val (form (.conj ((u₁ A).substN (σ A)) ((u₂ A).substN (σ A))))) (Fin.cases (val (form (.conj (u₁ A) (u₂ A)))) (Fin.cases (val (form ((u₁ A).substN (σ A))))
    (Fin.cases (val (form (u₁ A))) (Fin.cases (NumericLift.rebuild (u₁ A) (z A).dst (lhs (z A).val) (lhs (z A).cert)) (Fin.cases (val (form ((u₂ A).substN (σ A))))
    (Fin.cases (val (form (u₂ A))) (Fin.cases (NumericLift.rebuild (u₂ A) (z A).dst (rhs (z A).val) (rhs (z A).cert)) Fin.elim0))))))))))))))))))))
  have hρ : ∀ l, Small (fun A => ρ A l) :=
    (Fin.cases (.constant (term labels)) (Fin.cases (.constant (term N)) (Fin.cases (.constant (term table))
    (Fin.cases (.constant (term p)) (Fin.cases (.constant (term b)) (Fin.cases (.constant (term s))
    (Fin.cases (.constant (term log)) (Fin.cases (.constant (term bound)) (Fin.cases hz.first
    (Fin.cases hz.second.first (Fin.cases hz.second.second.first (Fin.cases hz.second.second.second
    (Fin.cases src.src (Fin.cases dst.src (Fin.cases (readVal (codePrice s₁)).out.src
    (Fin.cases (readVal (codePrice h₁)).out.src (Fin.cases hu (Fin.cases (readVal (codePrice s₂)).out.src
    (Fin.cases (readVal (codePrice h₂)).out.src (Fin.cases hv (fun l => Fin.elim0 l)))))))))))))))))))))
  have law := Der.fixed (σ := ρ) (pairSchemaProof k
    (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
    (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17) (.var 18) (.var 19)) hρ
  simp only [pairSchemaSub] at law
  exact useLaw (useLaw (useLaw (useLaw law src.cert) dst.cert) left) right

theorem objectDer
    (h : Syntax u₁) (hs : Syntax (fun A => (u₁ A).substN (σ A)))
    (hz : Below (fun A => Place.cost (z A)))
    (sub : Der (fun A => family k labels N table p b s log bound (u₁ A) (σ A) ((z A).child false))) :
    Der (fun A => family k labels N table p b s log bound (.ex (u₁ A)) (σ A) (z A)) := by
  unfold Place.cost at hz
  have src := (readTag 10 (readVal (n := n) (codePrice hs))).out
  have dst := (readTag 10 (readVal (n := n) (codePrice h))).out
  have hu := Lift.rebuildSmall h (Place.extend false hz.second.first (Place.left hz.second.second.first))
    (Place.right hz.second.second.first) (Place.left hz.second.second.second)
  let ρ (A : Aux.F) : Fin 17 → Term n :=
    (Fin.cases labels (Fin.cases N (Fin.cases table
    (Fin.cases p (Fin.cases b (Fin.cases s
    (Fin.cases log (Fin.cases bound (Fin.cases (z A).src
    (Fin.cases (z A).dst (Fin.cases (z A).val (Fin.cases (z A).cert
    (Fin.cases (val (form (.ex ((u₁ A).substN (σ A))))) (Fin.cases (val (form (.ex (u₁ A)))) (Fin.cases (val (form ((u₁ A).substN (σ A))))
    (Fin.cases (val (form (u₁ A))) (Fin.cases (NumericLift.rebuild (u₁ A) (Env.extended false (z A).dst (lhs (z A).val)) (rhs (z A).val) (lhs (z A).cert)) Fin.elim0)))))))))))))))))
  have hρ : ∀ l, Small (fun A => ρ A l) :=
    (Fin.cases (.constant (term labels)) (Fin.cases (.constant (term N)) (Fin.cases (.constant (term table))
    (Fin.cases (.constant (term p)) (Fin.cases (.constant (term b)) (Fin.cases (.constant (term s))
    (Fin.cases (.constant (term log)) (Fin.cases (.constant (term bound)) (Fin.cases hz.first
    (Fin.cases hz.second.first (Fin.cases hz.second.second.first (Fin.cases hz.second.second.second
    (Fin.cases src.src (Fin.cases dst.src (Fin.cases (readVal (codePrice hs)).out.src
    (Fin.cases (readVal (codePrice h)).out.src (Fin.cases hu (fun l => Fin.elim0 l))))))))))))))))))
  have law := Der.fixed (σ := ρ) (objectSchemaProof k
    (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
    (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16)) hρ
  simp only [objectSchemaSub] at law
  exact useLaw (useLaw (useLaw law src.cert) dst.cert) sub

theorem numberDer
    (h : Syntax u₁) (hs : Syntax (fun A => (u₁ A).substN (Aux.under (σ A))))
    (hz : Below (fun A => Place.cost (z A)))
    (same : Der (fun A => compatible (val (n := n) (form (.exN (u₁ A))))
      (val (form (.exN ((u₁ A).substN (Aux.under (σ A))))))))
    (sub : Der (fun A => family k labels N table p b s log bound (u₁ A) (Aux.under (σ A)) ((z A).child true))) :
    Der (fun A => family k labels N table p b s log bound (.exN (u₁ A)) (σ A) (z A)) := by
  unfold Place.cost at hz
  have src := (readTag 11 (readVal (n := n) (codePrice hs))).out
  have dst := (readTag 11 (readVal (n := n) (codePrice h))).out
  have hu := Lift.rebuildSmall h (Place.extend true hz.second.first (Place.left hz.second.second.first))
    (Place.right hz.second.second.first) (Place.left hz.second.second.second)
  let ρ (A : Aux.F) : Fin 17 → Term n :=
    (Fin.cases labels (Fin.cases N (Fin.cases table
    (Fin.cases p (Fin.cases b (Fin.cases s
    (Fin.cases log (Fin.cases bound (Fin.cases (z A).src
    (Fin.cases (z A).dst (Fin.cases (z A).val (Fin.cases (z A).cert
    (Fin.cases (val (form (.exN ((u₁ A).substN (Aux.under (σ A)))))) (Fin.cases (val (form (.exN (u₁ A)))) (Fin.cases (val (form ((u₁ A).substN (Aux.under (σ A)))))
    (Fin.cases (val (form (u₁ A))) (Fin.cases (NumericLift.rebuild (u₁ A) (Env.extended true (z A).dst (lhs (z A).val)) (rhs (z A).val) (lhs (z A).cert)) Fin.elim0)))))))))))))))))
  have hρ : ∀ l, Small (fun A => ρ A l) :=
    (Fin.cases (.constant (term labels)) (Fin.cases (.constant (term N)) (Fin.cases (.constant (term table))
    (Fin.cases (.constant (term p)) (Fin.cases (.constant (term b)) (Fin.cases (.constant (term s))
    (Fin.cases (.constant (term log)) (Fin.cases (.constant (term bound)) (Fin.cases hz.first
    (Fin.cases hz.second.first (Fin.cases hz.second.second.first (Fin.cases hz.second.second.second
    (Fin.cases src.src (Fin.cases dst.src (Fin.cases (readVal (codePrice hs)).out.src
    (Fin.cases (readVal (codePrice h)).out.src (Fin.cases hu (fun l => Fin.elim0 l))))))))))))))))))
  have law := Der.fixed (σ := ρ) (numberSchemaProof k
    (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
    (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16)) hρ
  simp only [numberSchemaSub] at law
  exact useLaw (useLaw (useLaw (useLaw law src.cert) dst.cert) same) sub

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
