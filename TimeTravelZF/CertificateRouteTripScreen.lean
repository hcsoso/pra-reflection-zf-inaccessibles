import TimeTravelZF.CertificateRouteTripFrame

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



def screenInputs (k : Nat) := Formula.conj (FamilyCode.ready k)
  (.conj (FamilyCode.grade k) (FamilyCode.moving k))

def screenLaw (k : Nat) := Formula.imp (screenInputs k) ((Transit.before k).subst Transit.screenMap)

def screenProof (k : Nat) : Proof [] (screenLaw k) := by
  unfold screenLaw
  rw [Transit.screenEq]
  refine .impIntro ?_
  have h : Proof [screenInputs k] (screenInputs k) := .logical (.premise .zero)
  have grade : Proof [screenInputs k] (.eq (.var 9) .one) := h.conjRight.conjLeft
  exact .conjIntro h.conjLeft (.conjIntro
    (TreeScan.replaceBound grade.symmEq (.refl _) (withinSelf _))
    h.conjRight.conjRight.conjLeft.conjLeft)

def screenProcedure (k : Nat) (bound : Slot.formulaPeak (screenLaw k) < s.arity) :
    Procedure s [] (screenLaw k) := by
  have h := Procedure.fixed (slot := s) (Γ := []) Term.var (screenProof k) bound
  rw [Formula.subst_var] at h
  exact h

def screen {τ : Slots 2 29} (v : Admissible localInputs τ (layer B))
    (input : S.fact (s.form τ (screenInputs k)))
    (tree : ∀ d, s.expr (τ d) (Provenance.address (.var 14)) = p.address.value (2+d))
    (cap : Slot.formulaPeak (screenLaw k) < s.arity) : Trip p k := by
  have law := S.applyProcedure v p.address.good (screenProcedure k cap)
  unfold screenLaw at law
  exact fromFrame p v Transit.screenMap (applyFact p.address.good v law input) tree

end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode