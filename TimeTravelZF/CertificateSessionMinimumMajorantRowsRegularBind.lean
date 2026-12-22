import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularPair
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

def objectSchema (k : Nat) (labels N table p b s log bound y v x c f g f₁ g₁ d₁ : Term n) :=
  let data := rule k labels N table p b s log bound
  Formula.imp (.eq f (tagTerm 10 f₁)) (.imp (.eq g (tagTerm 10 g₁))
    (.imp (data (Env.extended false y (lhs x)) (Env.extended false v (lhs x)) (rhs x) (lhs c) f₁ g₁ d₁)
      (data y v x c f g (TreeScan.node (Cert.header g x v (Cert.pointer c)) d₁ .zero))))

def objectSchemaProof (k : Nat) (labels N table p b s log bound y v x c f g f₁ g₁ d₁ : Term n) :
    Proof [] (objectSchema k labels N table p b s log bound y v x c f g f₁ g₁ d₁) := by
  refine introduce4 (fun {Γ} src dst ih info => ?_)
  have eq := Proof.conjLeft info
  have link := Proof.conjLeft (Proof.conjRight info)
  have h := Proof.conjRight (Proof.conjRight info)
  have tree := Parametric.relabel (.refl _) src (.refl _) (Proof.conjLeft h)
  have both := Proof.conjRight h
  have phys := LeastEdges.unpackObject tree (Proof.conjLeft (Proof.conjLeft both))
  have read := LeastSlots.unpackObject tree (Proof.conjRight (Proof.conjLeft both))
  have deep := LeastDeep.unpackObject tree (Proof.conjRight both)
  have bits := Parametric.object tree
  have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
  have sub := fromRule ih (NumericLift.extendObjects false _ eq) nums
    (.conjRight (.conjRight bits)) phys read deep
  have rest := Proof.conjRight sub
  exact .conjIntro (LeastLift.castHead dst (.conjLeft bits)
    (Nested.packObject (Cert.pointer c) .zero (.conjLeft (.conjRight bits)) (.conjLeft sub)))
    (.conjIntro (.conjIntro
      (Seal.Edges.castRoot dst (Ledger.Physical.object (.conjLeft (.conjLeft rest))))
      (Ledger.Slots.castRoot dst (TreeCheck.object (.conjRight (.conjLeft rest)))))
      (LeastDeep.castRoot dst (Deep.object (.conjRight rest))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8200000 in
theorem objectSchemaSub (k : Nat) (σ : Fin 17 → Term n) :
    (objectSchema k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16)).subst σ =
      objectSchema k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) (σ 11) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) := by
  (subst_formulas objectSchema)
  all_goals simp only [Term.subst]
  all_goals rfl

def numberSchema (k : Nat) (labels N table p b s log bound y v x c f g f₁ g₁ d₁ : Term n) :=
  let data := rule k labels N table p b s log bound
  Formula.imp (.eq f (tagTerm 11 f₁)) (.imp (.eq g (tagTerm 11 g₁)) (.imp (compatible g f)
    (.imp (data (Env.extended true y (lhs x)) (Env.extended true v (lhs x)) (rhs x) (lhs c) f₁ g₁ d₁)
      (data y v x c f g (TreeScan.node (Cert.header g x v (Cert.pointer c)) d₁ .zero)))))

def numberSchemaProof (k : Nat) (labels N table p b s log bound y v x c f g f₁ g₁ d₁ : Term n) :
    Proof [] (numberSchema k labels N table p b s log bound y v x c f g f₁ g₁ d₁) := by
  refine introduce5 (fun {Γ} src dst same ih info => ?_)
  have eq := Proof.conjLeft info
  have link := Proof.conjLeft (Proof.conjRight info)
  have h := Proof.conjRight (Proof.conjRight info)
  have tree := Parametric.relabel (.refl _) src (.refl _) (Proof.conjLeft h)
  have both := Proof.conjRight h
  have phys := LeastEdges.unpackNumber tree (Proof.conjLeft (Proof.conjLeft both))
  have read := LeastSlots.unpackNumber tree (Proof.conjRight (Proof.conjLeft both))
  have deep := LeastDeep.unpackNumber tree (Proof.conjRight both)
  have bits := Parametric.number tree
  have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
  have sub := fromRule ih (NumericLift.extendObjects true _ eq) nums
    (.conjRight bits) phys read deep
  have rest := Proof.conjRight sub
  have root := LeastDeep.entry link (Signature.reverse same) (Proof.conjLeft h) (Proof.conjRight both)
  exact .conjIntro (LeastLift.castHead dst (.conjLeft bits)
    (Nested.packNumber (Cert.pointer c) .zero (.conjLeft sub)))
    (.conjIntro (.conjIntro
      (Seal.Edges.castRoot dst (Ledger.Physical.number (.conjLeft (.conjLeft rest))))
      (Ledger.Slots.castRoot dst (TreeCheck.number (.conjRight (.conjLeft rest)))))
      (LeastDeep.castRoot dst (Deep.make _ _ (.conjIntro (Truth.cast dst (.refl _) root)
        (.conjIntro (inactive (by decide))
          (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ (.conjRight rest)))))))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8200000 in
theorem numberSchemaSub (k : Nat) (σ : Fin 17 → Term n) :
    (numberSchema k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16)).subst σ =
      numberSchema k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) (σ 11) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) := by
  (subst_formulas numberSchema)
  all_goals simp only [Term.subst]
  all_goals rfl

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
