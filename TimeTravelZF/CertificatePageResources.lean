import TimeTravelZF.CertificatePageIssue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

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

def pair (k : Nat) := afterPair k Transit.header Transit.row Transit.tree
def destination (k : Nat) := afterSite k Transit.header Transit.row Transit.tree (.var 17) (.var 18)
def moved (k : Nat) := advanced k Transit.header Transit.row Transit.tree
def ready (k : Nat) := Formula.conj ((pair k).ready (destination k)) (lower (pair k).key .one)
def budget (k : Nat) := lower (fuel (pair k).page) (.unary gradeCode (.var 24))

def page (k : Nat) (σ : Slots 2 26) := Pattern.expr (σ 0) (pair k).page

theorem budgetEq (k : Nat) (σ : Slots 2 26) (v : σ 0 24 = value body) :
    Pattern.form σ (budget k) = covers (page k σ) body := by
  have e (t u : Term 26) :
      Pattern.form σ (lower (fuel t) (.unary gradeCode u)) =
        SourceProgram.Checked.NumeralOrder.bound (available (Pattern.expr (σ 0) t))
          (SourceProgram.Checked.RankRead.grade (Pattern.expr (σ 0) u)) := by rfl
  unfold budget
  rw [e]
  change SourceProgram.Checked.NumeralOrder.bound _ (SourceProgram.Checked.RankRead.grade (σ 0 24)) = _
  rw [v]
  rfl

structure Resources (S : Site B) (k : Nat) (σ : Slots 2 26) where
  valid : Admissible localInputs σ (layer B)
  advanced : S.fact (Pattern.form σ (moved k))
  prepared : S.fact (Pattern.form σ (ready k))
  coverage : S.fact (covers (page k σ) body)

def unpack (v : Admissible localInputs σ (layer B)) (eq : σ 0 24 = value body)
    (r : S.fact (Pattern.form σ (Transit.funded k))) : Resources S k σ := by
  have ctx := S.inside.valid 0
  have l := Pattern.formProof v.valid (moved k)
  have q := Pattern.formProof v.valid (ready k)
  have h := Pattern.formProof v.valid (budget k)
  have full : Row localInputs (layer B) (S.inside.tail 0)
      (Assembly.conj (Pattern.form σ (moved k))
        (Assembly.conj (Pattern.form σ (ready k)) (Pattern.form σ (budget k)))) := r
  let rest := full.right ctx (andOk q h)
  refine ⟨v,full.left ctx l,rest.left ctx q,?_⟩
  rw [← budgetEq k σ eq]
  exact rest.right ctx h

def resources (q : Issued S s k τ A) (room : Slot.formulaPeak (Transit.issueLaw k) < s.arity) :
    Resources S k q.arrival.trip.slots := by
  have low : Slot.formulaPeak (Transit.funded k) < s.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room
  exact unpack q.arrival.trip.valid (q.arrival.trip.atQuote 0)
    (q.funded.cast (s.staticForm _ _ low).symmEq)

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
