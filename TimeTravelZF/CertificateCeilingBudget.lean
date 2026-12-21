import TimeTravelZF.CertificateCeilingExtract

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open PRLogic PRA
variable {Ξ₀ : List (Formula 2)}
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open SourceProgram.Checked.NumeralOrder (boundOk leftMove)
open ClaimCode.Matching (headArgs)
open Slot.compiled (two fixed)
namespace Ceiling

open AnswerCode.Route.Service (rootWidth source ρ localData)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Enumeration (position permittedAt)
open SourceProgram.Checked.RankRead (grade charge)
open SourceProgram (value valueOk)
variable {i d f : Term 2}

def doubleLaw : Proof (n := 3) [] (lower (.unary .succ (.unary .succ (.var 0))) (.var 0)) :=
  withinNext (withinNext (withinSelf _))

def double (ctx : Proof Δ (envOk w g)) (h : Proof Δ (expression w a)) :
    Row Δ w g (bound (successorCode (successorCode a)) a) := by
  have args : ∀ j, Proof Δ (expression w (headArgs a a a j)) :=
    fun j => Fin.cases h (Fin.cases h (Fin.cases h (fun k => Fin.elim0 k))) j
  exact Template.Standard.applyFixed (directValid args) (fromEnv ctx) doubleLaw

def price (k : Nat) (r : Term 2) := call (.binary (Fuel.price k) rootWidth source) r
def amountAt (k : Nat) (r : Term 2) := successorCode (successorCode (price k r))

theorem amountEq (k : Nat) (x : Term 2) :
    (Layout.amount k x).subst ρ = amountAt k (x.subst ρ) := by
  simp only [Layout.amount,Layout.next,Layout.priced,Layout.symbol,Layout.applyOne,appCode,cons,
    Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst]
  rfl

def amountValid (k : Nat) (hr : Proof Δ (expression w r)) : Proof Δ (expression w (amountAt k r)) :=
  appOne .succ (appOne .succ (callOk (Fuel.priceOk k rootWidth source) hr))

def projection (k : Nat) (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r)) :
    Row Δ w g (bound (amountAt k r) (call (.binary Fuel.allowance rootWidth source) r)) := by
  have mid := callOk (Fuel.priceOk k rootWidth source) hr
  exact chain ctx (amountValid k hr) mid (callOk (Fuel.allowanceOk rootWidth source) hr)
    (double ctx mid) (extract k ctx hr _ _)

def due (f : Term 2) := successorCode (successorCode (grade (value f)))
def dueOk (w f : Term 2) : Proof Δ (expression w (due f)) :=
  appOne .succ (appOne .succ (appOne gradeCode (valueOk _ _)))

def cover [Rooted Ξ₀] (k : Nat) (ctx : Proof Ξ₀ (envOk w g))
    (hr : Proof Ξ₀ (expression w r))
    (pos : Proof Ξ₀ (AnswerCode.Route.Enumeration.position (catalogue source) d f))
    (ok : Proof Ξ₀ (Bounds.inForm i f)) :
    Row Ξ₀ w g (bound (amountAt k r) (due f)) :=
  chain ctx (amountValid k hr) (callOk (Fuel.allowanceOk rootWidth source) hr) (dueOk w f)
    (projection k ctx hr) (charge ctx hr (permittedAt (Rooted.valid (Ξ₀ := Ξ₀)) pos ok))

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
