import TimeTravelZF.CertificateRouteTransit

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

def applyFact {j : Nat} {σ : Slots 2 j} {A C : Formula j}
    (ok : s.Good localInputs) (v : Admissible localInputs σ (layer B))
    (p : S.fact (s.form σ (.imp A C))) (h : S.fact (s.form σ A)) :
    S.fact (s.form σ C) :=
  ⟨_,applyRow (S.inside.valid 0) (s.formulaOk ok v C) p.check h.check⟩

structure Trip (p : S.Paid s) (k : Nat) where
  slots : Slots 2 26
  valid : Admissible localInputs slots (layer B)
  before : S.fact (s.form slots (Transit.before k))
  atTree : ∀ d, s.expr (slots d) (Inaccessible.Induction.Provenance.address Transit.tree) =
    p.address.value (2+d)
  atTail : ∀ d, slots d 23 = .unary Target.numerals keyTail
  atQuote : ∀ d, slots d 24 = SourceProgram.value body
  atWitness : ∀ d, slots d 25 = Pattern.index 1 d

namespace Trip
variable {p : S.Paid s} {k : Nat} (r : Trip p k)

theorem keys : s.plug r.slots Transit.selector = keyValues p.address.value := by
  funext d i
  refine Fin.cases (r.atTree d) (fun _ => r.atTail d) i

theorem bindings : s.plug r.slots Transit.binding = values p.address.value body := by
  funext d i
  refine Fin.cases (r.atTree d) (Fin.cases (r.atWitness d) (Fin.cases (r.atQuote d) (fun j => Fin.elim0 j))) i

def travel (cap : Slot.formulaPeak (Transit.law k) < s.arity)
    (small : Slot.formulaPeak keyForm < s.arity) :
    S.fact (s.form r.slots (Transit.after k)) := by
  have h := S.applyProcedure r.valid p.address.good (Transit.procedure k cap)
  have line : S.fact (s.form r.slots (keyForm.subst Transit.selector)) := by
    rw [← s.plugForm,r.keys]
    exact p.address.largeKey small
  have paid : S.fact (s.form r.slots (needed.subst Transit.binding)) := by
    rw [← s.plugForm,r.bindings]
    exact p.row
  unfold Transit.law at h
  have use := applyFact p.address.good r.valid h r.before
  exact applyFact p.address.good r.valid (applyFact p.address.good r.valid use line) paid

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode