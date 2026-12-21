import TimeTravelZF.CertificateRouteCharge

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
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open TreeScan.Travel.Funding (required)
open Inaccessible.Induction.Provenance (pageBalance)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (pageOf)
variable {m : Nat}


namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}

def Address.extend (a : S.Address s) (xs : List (Supply B)) :
    (Supply.add S xs).Address s := ⟨a.value,a.good,a.agrees,a.valid⟩

def paidAt (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (σ : Slots 2 m) (v : Admissible localInputs (Pattern.replace ρ σ) (W B))
    (t : Term m) (eq : B.argument = s.expr (σ 0) t)
    (credit : S.fact (previous (s.form σ (charge t))))
    (cap : Slot.formulaPeak chargeLaw < s.arity) :
    S.fact ((relocate s).form
      (values (fun d => (relocate s).expr (Pattern.replace ρ σ d) t) body) needed) := by
  have h : Slot.formulaPeak ClaimCode.shape < s.arity := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) cap
  let a := S.atTerm s ok σ v t eq
  refine a.paid cap h ?_
  have e := bring s ok σ v (charge t)
  rw [chargeAt] at e
  exact credit.cast e

structure Paid (S : Site B) (s : Slot 2) where
  address : S.Address s
  row : S.fact (s.form (values address.value body) needed)

def payment {D : Compiler.Layout} (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (σ : Slots 2 m) (v : Admissible localInputs (Pattern.replace ρ σ) (W B))
    (t : Term m) (eq : B.argument = s.expr (σ 0) t)
    (a : Supply D) (credit : S.fact (Supply.lift a))
    (shape : previous (s.form σ (charge t)) = Supply.lift a)
    (cap : Slot.formulaPeak chargeLaw < s.arity) : S.Paid (relocate s) :=
  ⟨S.atTerm s ok σ v t eq,S.paidAt s ok σ v t eq (shape.symm ▸ credit) cap⟩

def withPayment (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (σ : Slots 2 m) (v : Admissible localInputs (Pattern.replace ρ σ) (W B))
    (t : Term m) (eq : B.argument = s.expr (σ 0) t)
    (a : Supply B) (xs : List (Supply B))
    (shape : previous (s.form σ (charge t)) = Supply.lift a)
    (cap : Slot.formulaPeak chargeLaw < s.arity) :
    (Supply.add S (a :: xs)).Paid (relocate s) :=
  (Supply.add S (a :: xs)).payment s ok σ v t eq a (Supply.access S [] xs a) shape cap

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode