import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularTag
import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularSteps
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
open ObjectWalk

def Tests (n : Nat) :=
  ∀ {u : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num} {f s m q : Aux.F → Term n},
    Syntax u → Syntax (fun A => (u A).substN (σ A)) → Small f → Small s → Small m → Small q →
    Der (fun A => .imp (Joint.valid (f A) (val (form ((u A).substN (σ A)))) (s A) (m A) (q A))
      (Joint.valid (f A) (val (form (u A))) (s A) (m A) (q A)))

theorem atomDer (tests : Tests n) (r : Nat) (lt : r < 9) (u : Aux.F → Aux.F)
    (σ : Aux.F → Nat → Aux.Num) (z : Aux.F → Place n) (tag : ∀ A, Lift.tag (u A) = r)
    (hu : Syntax u) (hs : Syntax (fun A => (u A).substN (σ A))) (hz : Below (fun A => Place.cost (z A))) :
    Der (fun A => family k labels N table p b s log bound (u A) (σ A) (z A)) := by
  unfold Place.cost at hz
  have cert : Small (fun A => fst (Cert.pointer (z A).cert)) :=
    Place.one .leftCode (Place.one .rightCode (Place.one .rightCode (Place.one .rightCode
      (Place.one .leftCode (Place.one .pred hz.second.second.second)))))
  have ref : Small (fun A => tagTerm 8 (Links.sourceF (refAt (fst (Cert.pointer (z A).cert))))) :=
    (Equal.binary .nodeCode (.fixed (.refl _))
      (.refl (Place.one .leftCode (Place.one .rightCode (Place.one .leftCode (Place.one .rightCode cert)))))).src
  have movesAt : Der (fun A => moves s (z A).src (z A).cert
      (val (form ((u A).substN (σ A)))) (val (form (u A)))) :=
    tests hu hs ref (.constant (term s)) (Place.one .rightCode (Place.one .rightCode cert))
      (Place.one .leftCode (Place.one _ hz.first))
  have shape (A : Aux.F) : NumericLift.rebuild (u A) (z A).dst (z A).val (z A).cert =
      TreeScan.node (Cert.header (val (form (u A))) (z A).val (z A).dst (Cert.pointer (z A).cert)) .zero .zero := by
    have h : Lift.tag (u A) < 9 := by rw [tag]; exact lt
    cases q : u A <;> rw [q] at h <;> first | rfl | simp [Lift.tag] at h
  let ρ (A : Aux.F) : Fin 14 → Term n :=
    (Fin.cases labels (Fin.cases N (Fin.cases table
    (Fin.cases p (Fin.cases b (Fin.cases s
    (Fin.cases log (Fin.cases bound (Fin.cases (z A).src
    (Fin.cases (z A).dst (Fin.cases (z A).val (Fin.cases (z A).cert
    (Fin.cases (val (form ((u A).substN (σ A)))) (Fin.cases (val (form (u A))) Fin.elim0))))))))))))))
  have hρ : ∀ l, Small (fun A => ρ A l) :=
    (Fin.cases (.constant (term labels)) (Fin.cases (.constant (term N)) (Fin.cases (.constant (term table))
    (Fin.cases (.constant (term p)) (Fin.cases (.constant (term b)) (Fin.cases (.constant (term s))
    (Fin.cases (.constant (term log)) (Fin.cases (.constant (term bound)) (Fin.cases hz.first
    (Fin.cases hz.second.first (Fin.cases hz.second.second.first (Fin.cases hz.second.second.second
    (Fin.cases (readVal (codePrice hs)).out.src (Fin.cases (readVal (codePrice hu)).out.src (fun l => Fin.elim0 l)))))))))))))))
  have law := Der.fixed (σ := ρ) (leafSchemaProof r lt k
    (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
    (.var 10) (.var 11) (.var 12) (.var 13)) hρ
  simp only [leafSchemaSub] at law

  simp only [family,shape]
  exact useLaw (useLaw (useLaw (useLaw law (tagDer hu tag))
    (keepDer hu hs tag)) (signatureDer hu hs)) movesAt

theorem rules (tests : Tests n) (k : Nat) (labels N table p b s log bound : Term n) :
    Lift.Rules (Place.plan n) (family k labels N table p b s log bound) where
  atom := atomDer tests
  conj _ _ _ _ hu hs hw ht hz l r := pairDer hu hs hw ht hz l r
  obj _ _ _ hu hs hz h := objectDer hu hs hz h
  num u σ _ hu hs hz h := by
    have same := signatureDer (n := n) (u := fun A => .exN (u A)) (σ := σ)
      ((Below.constant 11).join hu) ((Below.constant 11).join hs)
    exact numberDer hu hs hz same h

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
