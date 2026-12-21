
import TimeTravelZF.CertificateJournalLast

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


open Inaccessible.Induction.Stored
open Arithmetic.Certificate.Uniform.Fields (lookupStored)
open Arithmetic.Certificate.Parameter.Gates (split)
open TreeScan.Travel.Agreement.ProofTree.Depth
namespace Register
variable {P : Formula 1} {x y : Term n} {A B R : Formula n}

def append (gt : 3 < slot.arity) (row : Procedure slot Δ (Inaccessible.Induction.Stored.check P x))
    (old : Procedure slot Δ (Inaccessible.Induction.Stored.valid P g)) : Procedure slot Δ (Inaccessible.Induction.Stored.valid P (Travel.snoc g x)) := by
  let E := Travel.mem (Travel.snoc (rise g) (rise x)) (.var 0)
  have law : Procedure slot Δ (.imp (Inaccessible.Induction.Stored.check P x)
      (.imp (Inaccessible.Induction.Stored.valid P g) (Inaccessible.Induction.Stored.valid P (Travel.snoc g x)))) := by
    refine .impIntro (.impIntro ?_)
    unfold Inaccessible.Induction.Stored.valid
    rw [show rise (Travel.snoc g x) = Travel.snoc (rise g) (rise x) by
      simp only [rise,Travel.snoc,TreeScan.push,Term.rename_binary,Term.rename_zero]]
    refine .allIntro (.impIntro ?_)
    let Ξ := E :: (Inaccessible.Induction.Stored.valid P g :: Inaccessible.Induction.Stored.check P x :: Δ).map Formula.weaken
    have hit : Procedure slot Ξ E := .logical (.premise .zero)
    refine either gt ((splitTail gt _ _ _).impElim hit) ?_ ?_
    · have prior : Procedure slot (Travel.mem (rise g) (.var 0) :: Ξ) (Inaccessible.Induction.Stored.valid P g).weaken :=
        .logical (.premise (.succ (.succ .zero)))
      rw [wkValid] at prior
      exact lookupStored prior (.logical (.premise .zero))
    · have fresh : Procedure slot (Formula.eq (rise x) (.var 0) :: Ξ)
          (Inaccessible.Induction.Stored.check P x).weaken :=
        .logical (.premise (.succ (.succ (.succ .zero))))
      rw [wkCheck] at fresh
      exact reuse gt (.logical (.premise .zero)) fresh
  exact (law.impElim row).impElim old

end Register
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
