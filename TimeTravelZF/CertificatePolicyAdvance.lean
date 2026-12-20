import TimeTravelZF.CertificatePolicyTagged

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Annotated (put params)
variable {A : Formula (n+1)}

def keep (k : Nat) (pol : Program 3) (c a : Term n) (A : Formula (n+1)) :=
  Formula.all (.imp A (.conj
    (Inputs.passes (checks k pol) (.unary .succ (.var 0)) (Launch.root k (rise c) (rise a)))
    (atSuccessor A)))

def join {D E : Formula n} (gt : 3 < slot.arity) (p : Procedure slot Δ D)
    (q : Procedure slot Δ E) : Procedure slot Δ (.conj D E) :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro (.conjIntro
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) p) q

theorem openKeep (k : Nat) (pol : Program 3) (c a : Term n) (A : Formula (n+1)) :
    (keep k pol c a A).weaken =
      Formula.all ((Formula.imp A (.conj
        (Inputs.passes (checks k pol) (.unary .succ (.var 0)) (Launch.root k (rise c) (rise a)))
        (atSuccessor A))).rename (Fin.cases 0 (fun i => i.succ.succ))) := rfl

def toMarch (room : Room k slot) (pol : Program 3) (c a : Term n) (A : Formula (n+1)) :
    Procedure slot Δ (.imp (keep k pol c a A)
      (march k pol (Launch.amount c) (Launch.root k c a) A)) := by
  let Γ := A :: (keep k pol c a A :: Δ).map Formula.weaken
  have h : ArithmeticRow Γ (keep k pol c a A).weaken := .logical (.premise (.succ .zero))
  rw [openKeep] at h
  have step := ArithmeticRow.allElim (.var 0) h
  rw [Formula.open_fresh] at step
  have both := step.impElim (.logical (.premise .zero))
  refine .impIntro (.allIntro (.impIntro (join room.wide ?_ (.small room.wide both.conjRight))))
  rw [rootRise]
  simp only [Launch.amount,rise,Term.rename_unary]
  exact securePath room (.small room.wide both.conjLeft)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
