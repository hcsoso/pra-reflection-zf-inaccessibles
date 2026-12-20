import TimeTravelZF.CertificateSessionGeometry

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Geometry

open Arithmetic.Certificate.Parameter.Gates (tests)

def invariant (k : Nat) (pol : Program 3) (c a i : Term n) :=
  let g := Launch.root k c a
  Formula.imp (Inputs.passes (checks k pol) i g) (holds k (reg k pol g i))

theorem invariantFree (k : Nat) (pol : Program 3) (c a i : Term n) :
    QuantifierFree (invariant k pol c a i) := by
  repeat' constructor

theorem invariantSub (f : Fin n → Term m) (k : Nat) (pol : Program 3) (c a i : Term n) :
    (invariant k pol c a i).subst f =
      invariant k pol (c.subst f) (a.subst f) (i.subst f) := by
  simp only [invariant,Formula.subst,Inputs.passes,Inputs.bad,subHolds,reg,
    Term.subst_binary,Term.subst_zero,rootSub]

def inductionGeometry (room : Fits k slot) (pol : Program 3) (c a i : Term n) :
    Procedure slot Δ (invariant k pol c a i) := by
  let A := invariant k pol (rise c) (rise a) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (invariantFree _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,invariantSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (beginAt room pol c a)
    · simp only [A,atSuccessor,invariantSub,stepRise,Term.subst,Fin.cases_zero]
      let g := Launch.root k (rise c) (rise a)
      let B := Inputs.passes (checks k pol) (.unary .succ (.var 0)) g
      have both := tests room.wide (show Procedure slot (B :: A :: Δ.map Formula.weaken) B
        from .logical (.premise .zero))
      exact .impIntro (.impIntro (advance room pol g (.var 0)
        (guardAt room.wide both.conjRight)
        (.impElim (.logical (.premise (.succ .zero))) both.conjLeft)))
  simpa only [A,Formula.instantiate,invariantSub,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim i all


end Geometry
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
