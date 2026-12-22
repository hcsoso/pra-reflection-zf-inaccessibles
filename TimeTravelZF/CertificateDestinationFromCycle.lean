import TimeTravelZF.CertificateDestinationProject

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

def Resources.physicalRow (res : Resources S k σ)
    (v : Admissible localInputs ν (layer B))
    (sync : synchronized ν σ)
    (hp : Proof localInputs (expression (layer B) p₀))
    (row : S.fact (Pattern.form ν (cyclePhysical k))) :
    S.fact (Pattern.form (canonical (arrived k σ (padded ν 17) (padded ν 18) p₀))
      (FamilyCode.physical k)) := by
  have e := Template.Alignment.specializePlain v (writeMap k) (FamilyCode.physical k)
  rw [writePhysical] at e
  let u := arrived k σ (padded ν 17) (padded ν 18) p₀
  let uv := res.arrivedOk (paddedOk v 17) (paddedOk v 18) hp
  have wv : ∀ i, Proof localInputs (expression (layer B) (written ν k i)) :=
    fun i => Pattern.exprProof _ (v.valid 0) _
  let l := directValid (xs := fun i => written ν k (keepPhysical i)) (fun i => wv (keepPhysical i))
  let r := directValid (xs := fun i => u (keepPhysical i)) (fun i => uv (keepPhysical i))
  let agree := Template.Alignment.form l.stable r.stable (sync.recover k (padded ν 18) p₀)
    (FamilyCode.physical k)
  exact Row.cast row (e.eqTrans ((physicalProject (B := B) k wv).eqTrans
    (agree.eqTrans (physicalProject (B := B) k uv).symmEq)))

theorem cycleBound (k : Nat) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity) :
    Slot.formulaPeak (cyclePhysical k) < slot.arity := by
  have a : max (Slot.formulaPeak (Cycle.start k (.eq .zero .zero)))
      (Slot.formulaPeak (Cycle.finish k (.eq .zero .zero))) < slot.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) bound
  have b : Slot.formulaPeak (Cycle.finish k (.eq .zero .zero)) < slot.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) a
  exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) b

def Resources.fromCycle (res : Resources S k σ)
    (ok : slot.Good localInputs) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (v : Admissible localInputs ν (layer B)) (sync : synchronized ν σ)
    (hp : Proof localInputs (expression (layer B) p₀)) {J : Formula 29}
    (row : S.fact (slot.form ν (Cycle.finish k J))) :
    S.fact (Pattern.form (canonical (arrived k σ (padded ν 17) (padded ν 18) p₀))
      (FamilyCode.physical k)) := by
  let a := (slot.scope ok).syntaxOk v (cyclePhysical k)
  let first := Row.left (S.inside.valid 0) a row
  exact res.physicalRow v sync hp
    (first.cast (slot.staticForm ν (cyclePhysical k) (cycleBound k bound)).symmEq)

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode