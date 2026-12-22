import TimeTravelZF.CertificateSessionHistoryStartEvalApply

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.LaunchLog
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot.Launch (Symbols TestPlan)
open Pattern (eval Slots)
open Pattern.Standard (sat add sound)
open Template (HistoryRow)
open MinimumFold (Proposal)
variable {n m : Nat} {Δ : List (Formula 2)} {ρ : Fin 2 → Nat}
set_option maxHeartbeats 260000
set_option pp.maxSteps 130

variable {L : HistoryInduction.Language} {a b w g x y : Term 2}

/-- Read the cut formula from the minor sequent. The final check still
    tests the full major and minor sequents under the same context. -/
def readConclusion (L : HistoryInduction.Language) (y : Term 2) :=
  Term.unary headP (.unary headP (Scan.read (rules L).scanner y))

def combine (L : HistoryInduction.Language) (x y : Term 2) :=
  Scan.MP.code (readConclusion L y) x y

theorem reads.conclusion (h : reads ρ L w g a y) :
    eval ρ (readConclusion L y) = eval ρ a := by
  let A := (rules L).ok y w g a
  have r : Proof [A] (.eq (Scan.read (rules L).scanner y) (seq w g a)) := .logical (.premise .zero)
  have tail : Proof [A] (.eq (.unary headP (Scan.read (rules L).scanner y)) (cons g a)) :=
    (mapOne headP r).eqTrans (pairFields.headNode _ _)
  have goal : Proof [A] (.eq (readConclusion L y) a) :=
    (mapOne headP tail).eqTrans (pairFields.headNode _ _)
  exact sound goal ρ (add (fun _ r => nomatch r) (A := A) h)

theorem reads.assembled {z : Term 2} (h : reads ρ L w g a y) (main : eval ρ x = eval ρ z) :
    eval ρ (combine L x y) = eval ρ (Scan.MP.code a z y) := by
  simp only [combine, Scan.MP.code, Pattern.consEval, h.conclusion, main]

theorem reads.combine (major : reads ρ L w g (arrow a b) x) (minor : reads ρ L w g a y) :
    reads ρ L w g b (LaunchLog.combine L x y) :=
  (major.apply minor).shift (minor.assembled rfl) rfl

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.LaunchLog
