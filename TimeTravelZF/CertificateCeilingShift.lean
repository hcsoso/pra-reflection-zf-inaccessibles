import TimeTravelZF.CertificateCeilingDirect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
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

open AnswerCode.Route.Service (ρ rootWidth source)
open Walk (Action)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

structure HeaderBound (Δ : List (Formula 2)) (k : Nat) (w b r : Term 2) where
  valid : Proof Δ (expression w r)
  aligned : Proof Δ (.eq b (physicalAt k r))

namespace HeaderBound
variable {j : Nat}
def direct (k : Nat) (p : Nat → Term 2) (d : Nat)
    (ok : Proof Δ (expression w (Pattern.replace ρ (Layout.slotsFor k p) d 20))) :
    HeaderBound Δ k w (Pattern.replace ρ (Layout.slotsFor k p) d 21)
      ((p (d+1+1)).subst ρ) := by
  refine ⟨ok,?_⟩
  rw [directHeader]
  exact .refl _

def shift (h : HeaderBound Δ j w b r) :
    HeaderBound Δ j (.unary .succ w) (up b) (up r) := by
  let z : Action 2 := .shift
  have eq := Action.shiftTerm (Δ := Δ) .zero r
  have p : Proof Δ (.eq (z.term .zero (price j r)) (price j (up r))) :=
    Template.Root.app z .one (.binary (Fuel.price j) rootWidth source)
      ((z.link .zero r .zero).eqTrans (mapTwo .nodeCode eq.symmEq (z.empty _)))
  have args : ∀ i, Proof Δ (.eq (z.term .zero (roots j r i)) (roots j (up r) i)) :=
    fun i => Fin.cases p (Fin.cases eq.symmEq (fun l => Fin.elim0 l)) i
  exact ⟨Instancing.shiftOk h.valid,(Action.shiftTerm .zero b).eqTrans
    ((Template.Root.congr z .zero h.aligned).eqTrans
      (Template.Standard.copyExpr z .zero _ _ args (physical j)))⟩

def pay (h : HeaderBound Δ j w b r) (ctx : Proof Δ (envOk w g)) :
    Row Δ w g (bound b (amountAt j r)) :=
  (fromHeader j ctx h.valid).cast (leftMove h.aligned.symmEq _)

end HeaderBound

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
