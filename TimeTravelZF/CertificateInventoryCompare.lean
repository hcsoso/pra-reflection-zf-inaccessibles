import TimeTravelZF.CertificateInventoryBounds

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 450000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)




open Walk (var raisedNext raisedZero)


open Compiler.Layout (localInputs)
open Inaccessible.Induction


open Inaccessible.Induction.Provenance.Frozen

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}


namespace Trip
variable {k : Nat} (p : S.Paid s) {σ : Slots 2 26}




open Pattern (extend replace)




open Provenance (afterPair afterSite advanced)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Admission.Verify.Issue (covers available)
open SourceProgram (value)
variable {m : Nat} {τ : Slots 2 m} {A : Formula m}

namespace Issued



open Provenance.Restart.Cutoff.Guarded.Dynamic (subL subR)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Alignment.specializePlain)
open ClaimCode.Path.ArithmeticRead renaming direct → canonical

open Template.Bundle (Family front)
open Provenance.Restart.Cutoff.Guarded
open Provenance.Restart.Cutoff.Guarded.Dynamic
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Provenance
variable {slot : Slot 2} {q : Fin 4 → Term 2}





set_option maxHeartbeats 1500000


open Uniform.Fields (exprSub)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)


variable {ν : Slots 2 29} {t₀ p₀ : Term 2}

open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied
open ClaimCode.Operand.Closure.Archive
open ClaimCode.Operand.Closure.Archive.Descent
open Admission.Verify.Issue.Journal.Return (Spec)
variable {l₀ s₀ : Term 2}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked (stockAt live freeAt respond world)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming sites → oldSites
open Provenance.Restart.Cutoff.Guarded.Mode.Screen (site)
open Frozen (rowArgs)
open TreeScan.Travel
open Template.Alignment (specialize markedForm)
open Admission.Verify.Issue.Journal (siteList)
variable {test price : Program 1} {scan₀ : Program 3}
set_option maxHeartbeats 260000
set_option pp.maxSteps 320

def compareMarked {i j r : Nat} {ν₀ : Slots 2 i} {τ₀ : Slots 2 j}
    (good : slot.Good localInputs)
    (left : Admissible localInputs ν₀ (layer B)) (right : Admissible localInputs τ₀ (layer B))
    (f : Fin r → Term i) (g : Fin r → Term j)
    (same : ∀ d, Proof localInputs (.eq (slot.expr (ν₀ 0) (f d)) (slot.expr (τ₀ 0) (g d))))
    (A : Formula r) :
    Proof localInputs (.eq (slot.form ν₀ (A.subst f)) (slot.form τ₀ (A.subst g))) := by
  let u := directValid ((slot.plugOk good left f).valid 0)
  let v := directValid ((slot.plugOk good right g).valid 0)
  let e := markedForm slot u.stable v.stable same A
  exact (specialize slot good left f A).eqTrans (e.eqTrans (specialize slot good right g A).symmEq)

def inventoryArgs (k : Nat) (σ : Slots 2 26) (ν : Slots 2 29) (p : Term 2) :=
  Admission.Verify.Issue.Journal.args (bank k σ (σ 0 18) (numericFrame (Walk.var 1))) .zero .zero
    (cargo k σ (padded ν 17) (padded ν 18) (ν 0 19) p)

def Resources.inventoryValid (res : Resources S k σ)
    (v : Admissible localInputs ν (layer B)) (hp : Proof localInputs (expression (layer B) p₀)) :
    ∀ j, Proof localInputs (expression (layer B) (inventoryArgs k σ ν p₀ j)) :=
  Spec.inputsOk (bankOk (B := B) res.valid.valid res.logOk (numericOk S.challenge.frame) k)
    .zero .zero (res.cargoOk (paddedOk v 17) (paddedOk v 18) (v.valid 0 19) hp)

def SameScreen.alignStock (h : SameScreen ν σ)
    (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (hp : Proof localInputs (.eq (ν 0 20) p₀)) :
    ∀ j, Proof localInputs (.eq (slot.expr (ν 0) (unpackCycle k j))
      (slot.expr (canonical (inventoryArgs k σ ν p₀) 0) (unpackStock j))) := by
  have cap := cycleFields k bound
  have a : ν 0 21 = σ 0 0 := h 0 (by decide)
  have b : ν 0 27 = σ 0 17 := h 17 (by decide)
  have c : ν 0 10 = σ 0 18 := h 18 (by decide)
  have e : Proof localInputs (.eq (ν 0 10) (σ 0 18)) := by rw [c]; exact .refl _
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · change Proof localInputs (.eq (ν 0 21) (σ 0 0))
    rw [a]
    exact .refl _
  refine Fin.cases ?_ (fun j => ?_) j
  · have r := slot.staticTerm (Δ := localInputs) (ν 0) (cycleRow k).log cap.1
    rw [h.pages k] at r
    exact r.symmEq
  refine Fin.cases ?_ (fun j => ?_) j
  · have r := slot.staticTerm (Δ := localInputs) (ν 0) (cycleRow k).board cap.2.1
    rw [h.board k] at r
    exact r.symmEq
  refine Fin.cases hp (fun j => ?_) j
  refine Fin.cases ?_ (fun j => ?_) j
  · change Proof localInputs (.eq (ν 0 27) (σ 0 17))
    rw [b]
    exact .refl _
  refine Fin.cases (slot.staticTerm (ν 0) (padLabels (.var 17) 2) cap.2.2).symmEq (fun j => ?_) j
  refine Fin.cases (slot.staticTerm (ν 0) (padLabels (.var 18) 2) cap.2.2).symmEq (fun j => ?_) j
  refine Fin.cases e (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  exact Fin.cases e (Fin.cases e (Fin.cases e (Fin.cases e (fun i => Fin.elim0 i)))) j

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode