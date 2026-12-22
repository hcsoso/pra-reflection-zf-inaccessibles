import TimeTravelZF.CertificateDestinationFromCycle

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

def runDirectCycle (gt : 3 < slot.arity) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (J : Formula 29) : Procedure slot []
      (.imp (FamilyCode.moving k) (.imp (Cycle.start k J) (Cycle.finish k J))) := by
  refine .impIntro (.impIntro ?_)
  let Γ := [Cycle.start k J,FamilyCode.moving k]
  have a : Procedure slot Γ (FamilyCode.moving k) := .logical (.premise (.succ .zero))
  have b : Procedure slot Γ (Cycle.start k J) := .logical (.premise .zero)
  have r := Cycle.transfer gt bound Term.var J
    (by rw [Formula.subst_var]; exact a) (by rw [Formula.subst_var]; exact b) (Δ := Γ)
  rw [Formula.subst_var] at r
  exact r

def screenPhysical (paid : S.Paid slot)
    (gt : 3 < slot.arity) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (v : Admissible localInputs ν (layer B)) {J : Formula 29}
    (moving : S.fact (slot.form ν (FamilyCode.moving k)))
    (initial : S.fact (slot.form ν (Cycle.start k J)))
    (hp : Proof localInputs (expression (layer B) p₀)) :
    let slots := patch paid (slot.plug ν Transit.screenMap)
    Resources S k slots →
    S.fact (Pattern.form (canonical (arrived k slots (padded ν 17) (padded ν 18) p₀))
      (FamilyCode.physical k)) := by
  intro slots res
  let ok := paid.address.good
  let law := S.applyProcedure v ok (runDirectCycle gt bound J)
  let out := applyFact ok v (applyFact ok v law moving) initial
  exact res.fromCycle ok bound v (directSync paid) hp out

def runTrialCycle (D : Session) (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (Cycle.law D.k) < slot.arity)
    (p base a table t prev : Term m) :
    Procedure slot [] (.imp (D.certified p base a table t prev) (D.cycled p a table t)) :=
  .impIntro (D.cycleOf gt bound p base a table t prev (.logical (.premise .zero)))

def trialPhysical (D : Session) (paid : S.Paid slot) (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (Cycle.law D.k) < slot.arity)
    (v : Admissible localInputs τ (layer B))
    (p base a table t prev : Term m)
    (cert : S.fact (slot.form τ (D.certified p base a table t prev)))
    (hp : Proof localInputs (expression (layer B) p₀)) :
    let slots := patch paid (slot.plug τ (D.transitMap p a table t))
    let data := slot.plug τ (D.cycleMap p a table t)
    Resources S D.k slots →
    S.fact (Pattern.form (canonical (arrived D.k slots (padded data 17) (padded data 18) p₀))
      (FamilyCode.physical D.k)) := by
  intro slots data res
  let ok := paid.address.good
  let law := S.applyProcedure v ok (runTrialCycle D gt bound p base a table t prev)
  have out := applyFact ok v law cert
  unfold Session.cycled at out
  rw [← slot.plugForm] at out
  exact res.fromCycle ok bound (slot.plugOk ok v _) (trialSync D paid τ p a table t) hp out

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode