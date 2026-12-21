import TimeTravelZF.CertificateRouteBindings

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


open Compiler.Layout (localInputs)

def relocate (s : Slot 2) : Slot 2 where
  arity := s.arity
  symbols i := (s.symbols i).subst ρ
  unarySymbols i := (s.unarySymbols i).subst ρ

def good {s : Slot 2} (h : s.Good Uniform.hypotheses) : (relocate s).Good localInputs := by
  intro i
  have q := liftProof (h i)
  simp only [symbolOk,Formula.subst,Term.subst_binary,numberSubst,Term.subst_one] at q
  exact q

namespace Site
variable {B : Compiler.Layout} (S : Site B)
variable {m : Nat} {σ : Slots 2 m} {A : Formula m} {slot : Slot 2}

def populated : Template.Standard.Populated S.inside :=
  Template.Standard.populated _ S.dataOk

def applyProcedure (v : Admissible localInputs σ (layer B)) (ok : slot.Good localInputs)
    (p : Procedure slot [] A) : S.fact (slot.form σ A) :=
  p.run ok v S.inside

def applyArithmetic (v : Admissible localInputs σ (layer B)) (ok : slot.Good localInputs)
    (gt : 3 < slot.arity) (p : ArithmeticRow [] A) : S.fact (slot.form σ A) :=
  S.applyProcedure v ok (.small gt p)

def applyInduction (v : Admissible localInputs σ (layer B)) (ok : slot.Good localInputs)
    (gt : 3 < slot.arity) (compatible : slot.Compatible B.language)
    (p : InductionRow B.language [] A) :
    HistoryRow B.language localInputs (layer B) (S.inside.tail 0) (slot.form σ A) :=
  slot.transferTI ok compatible v S.populated p.raw (p.valid _ gt)

def getCompatible {z : Nat → Term 2}
    (h : ∀ d, Proof localInputs (.eq (raised d (T B)) (z d)))
    (bound : Slot.formulaPeak ClaimCode.shape < slot.arity) :
    S.fact (slot.form (values z body) ClaimCode.shape) :=
  S.fields.compatible.cast ((readBindings B.trial h body ClaimCode.shape).eqTrans
    (slot.staticForm _ _ bound))

def getAgreement {z : Nat → Term 2}
    (h : ∀ d, Proof localInputs (.eq (raised d (T B)) (z d)))
    (bound : Slot.formulaPeak ClaimCode.agrees < slot.arity) :
    S.fact (slot.form (values z body) ClaimCode.agrees) :=
  S.fields.agreement.cast ((readBindings B.trial h body ClaimCode.agrees).eqTrans
    (slot.staticForm _ _ bound))

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode