import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularLift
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

def introduce3 {P Q R R₀ : Formula n}
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ P → Proof Γ Q → Proof Γ R → Proof Γ R₀) :
    Proof [] (.imp P (.imp Q (.imp R R₀))) :=
  (.impIntro (.impIntro (.impIntro (proof (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))))

def introduce4 {P Q R S R₀ : Formula n}
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ P → Proof Γ Q → Proof Γ R → Proof Γ S → Proof Γ R₀) :
    Proof [] (.imp P (.imp Q (.imp R (.imp S R₀)))) :=
  (.impIntro (.impIntro (.impIntro (.impIntro (proof (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))))))

def introduce5 {P Q R S T R₀ : Formula n}
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ P → Proof Γ Q → Proof Γ R → Proof Γ S → Proof Γ T → Proof Γ R₀) :
    Proof [] (.imp P (.imp Q (.imp R (.imp S (.imp T R₀))))) :=
  (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (proof (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))))))

def introduce6 {P Q R S T U R₀ : Formula n}
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ P → Proof Γ Q → Proof Γ R → Proof Γ S → Proof Γ T → Proof Γ U → Proof Γ R₀) :
    Proof [] (.imp P (.imp Q (.imp R (.imp S (.imp T (.imp U R₀)))))) :=
  (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (proof (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))))))))

def introduce7 {P Q R S T U V R₀ : Formula n}
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ P → Proof Γ Q → Proof Γ R → Proof Γ S → Proof Γ T → Proof Γ U → Proof Γ V → Proof Γ R₀) :
    Proof [] (.imp P (.imp Q (.imp R (.imp S (.imp T (.imp U (.imp V R₀))))))) :=
  (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (proof (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))))))))

def pairSchema (k : Nat) (labels N table p b s log bound y v x c f g f₁ g₁ d₁ f₂ g₂ d₂ : Term n) :=
  let data := rule k labels N table p b s log bound
  Formula.imp (.eq f (joinCode 9 f₁ f₂)) (.imp (.eq g (joinCode 9 g₁ g₂))
    (.imp (data y v (lhs x) (lhs c) f₁ g₁ d₁) (.imp (data y v (rhs x) (rhs c) f₂ g₂ d₂)
      (data y v x c f g (TreeScan.node (Cert.header g x v (Cert.pointer c)) d₁ d₂)))))

def pairSchemaProof (k : Nat) (labels N table p b s log bound y v x c f g f₁ g₁ d₁ f₂ g₂ d₂ : Term n) :
    Proof [] (pairSchema k labels N table p b s log bound y v x c f g f₁ g₁ d₁ f₂ g₂ d₂) := by
  refine introduce5 (fun {Γ} src dst ih₁ ih₂ info => ?_)
  have eq := Proof.conjLeft info
  have link := Proof.conjLeft (Proof.conjRight info)
  have h := Proof.conjRight (Proof.conjRight info)
  have tree := Parametric.relabel (.refl _) src (.refl _) (Proof.conjLeft h)
  have both := Proof.conjRight h
  have phys := LeastEdges.split tree (Proof.conjLeft (Proof.conjLeft both))
  have read := LeastSlots.split tree (Proof.conjRight (Proof.conjLeft both))
  have deep := LeastDeep.split tree (Proof.conjRight both)
  have bits := Parametric.split tree
  have kids := Proof.conjRight bits
  have nums := arithmeticPair (castLink src dst link)
  have l := fromRule ih₁ eq (.conjLeft nums)
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
    (.conjLeft phys) (.conjLeft read) (.conjLeft deep)
  have r := fromRule ih₂ eq (.conjRight nums)
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))
    (.conjRight phys) (.conjRight read) (.conjRight deep)
  have l₀ := Proof.conjRight l
  have r₀ := Proof.conjRight r
  exact .conjIntro (LeastLift.castHead dst (.conjLeft bits) (Nested.combine (Cert.pointer c) (.conjLeft l) (.conjLeft r)))
    (.conjIntro (.conjIntro
      (Seal.Edges.castRoot dst (Ledger.Physical.combine (.conjLeft (.conjLeft l₀)) (.conjLeft (.conjLeft r₀))))
      (Ledger.Slots.castRoot dst (TreeCheck.combine (.conjRight (.conjLeft l₀)) (.conjRight (.conjLeft r₀)))))
      (LeastDeep.castRoot dst (Deep.combine (.conjRight l₀) (.conjRight r₀))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8200000 in
theorem pairSchemaSub (k : Nat) (σ : Fin 20 → Term n) :
    (pairSchema k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17) (.var 18) (.var 19)).subst σ =
      pairSchema k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) (σ 11) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) := by
  (subst_formulas pairSchema)
  all_goals simp only [Term.subst]
  all_goals rfl

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
