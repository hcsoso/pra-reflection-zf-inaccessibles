import TimeTravelZF.CertificateDestinationArrived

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

open Template.Bundle (front Family)
variable {q : Fin 4 → Term 2} {l₀ t₀ p₀ : Term 2}

def rel (f : Program 2) (a b : Term 2) :=
  Pattern.form (canonical (front a (front b Fin.elim0)))
    (.eq (.binary f (.var 0) (.var 1)) .one)

def relMove {Ξ : List (Formula 2)} (f : Program 2) {a b c d : Term 2}
    (e : Proof Ξ (.eq a b)) (h : Proof Ξ (.eq c d)) :
    Proof Ξ (.eq (rel f a c) (rel f b d)) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e
      (mapTwo .nodeCode h (.refl _)))))) (.refl _)

def Resources.edge (res : Resources S k σ)
    (start : Proof localInputs (.eq (σ 0 16) (q 0))) :
    S.fact ((Family.plain (Δ := localInputs) (Family.transition k)).atArgs
      (front (postArgs k σ 28) q)) := by
  let h : S.fact (rel Inaccessible.proper (σ 0 16) (postArgs k σ 28)) := res.progress.2.2.2
  exact Row.cast h (relMove Inaccessible.proper start (.refl _))

open Template.Bundle.Destination (exterior)
open Uniform.Fields (patternHead headPattern chooseInput exprSub)

theorem exteriorBudget (k : Nat) (q : Fin 4 → Term 2) (t : Term 2) :
    exterior k (q 1) (q 2) (q 3) t 21 =
      Pattern.expr (front t q) (Parameter.Procedure.budget k (.var 2) (.var 3)) := by
  have e : Parameter.Procedure.budget k (.var 2) (.var 3) =
      (headPattern k 21).subst chooseInput := (patternHead k 21 (by decide))
  unfold exterior
  rw [e,patternHead k 21 (by decide),exprSub,exprSub]
  apply congrArg (fun σ => Pattern.expr σ (headPattern k 21))
  funext j
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)) j

theorem legalRel (k : Nat) (t : Term 2) (q : Fin 4 → Term 2) :
    (Family.plain (Δ := localInputs) (Family.legalNext k)).atArgs (front t q) =
      rel (Inaccessible.game k).legal (exterior k (q 1) (q 2) (q 3) t 21) t := by
  rw [exteriorBudget]
  rfl

def Resources.legal (res : Resources S k σ)
    (hdr : Template.Bundle.Destination.headerOk localInputs k q (arrived k σ l₀ t₀ p₀)) :
    S.fact ((Family.plain (Δ := localInputs) (Family.legalNext k)).atArgs
      (front (postArgs k σ 28) q)) := by
  let h : S.fact (rel (Inaccessible.game k).legal (σ 0 0) (postArgs k σ 28)) := res.progress.2.2.1
  rw [legalRel]
  let e := hdr 21 (by decide)
  exact Row.cast h (relMove (Inaccessible.game k).legal e (.refl _))

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode