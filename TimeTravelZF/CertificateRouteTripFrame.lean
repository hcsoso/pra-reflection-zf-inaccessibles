import TimeTravelZF.CertificateRouteTripCore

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


theorem preserve (k : Nat) (σ : Slots 2 26) :
    s.form (patch p σ) (Transit.before k) = s.form σ (Transit.before k) := by
  rw [← Transit.coreEq,← s.plugForm,← s.plugForm]
  have e : s.plug (patch p σ) Transit.embed = s.plug σ Transit.embed := by
    funext d i
    let j : Fin 26 := ⟨i.val, by omega⟩
    have a : j ≠ 23 := by intro e; have h := congrArg Fin.val e; change i.val = 23 at h; omega
    have b : j ≠ 24 := by intro e; have h := congrArg Fin.val e; change i.val = 24 at h; omega
    have c : j ≠ 25 := by intro e; have h := congrArg Fin.val e; change i.val = 25 at h; omega
    change patch p σ d j = σ d j
    simp only [patch,a,b,c,↓reduceIte]
  rw [e]

def fromFrame {m : Nat} {τ : Slots 2 m} (v : Admissible localInputs τ (layer B))
    (f : Fin 26 → Term m)
    (pre : S.fact (s.form τ ((Transit.before k).subst f)))
    (tree : ∀ d, s.expr (τ d) (Provenance.address (f 22)) = p.address.value (2+d)) :
    Trip p k := by
  refine assemble p (s.plugOk p.address.good v f) ?_ ?_
  · rw [preserve,s.plugForm]
    exact pre
  · intro d
    have e := s.plugTerm (fun _ => τ d) f (Provenance.address Transit.tree)
    rw [subAddress] at e
    exact e.trans (tree d)

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode