import TimeTravelZF.CertificatePolicySound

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

namespace Register
open Countdown renaming lifted → upR
variable {R : Formula (n+1)}

def continueRun (gt : 3 < slot.arity) (k : Nat) (pol : Program 3) (c a : Term n)
    (R : Formula (n+1)) :
    Procedure slot Δ (.imp (sound R (checks k pol) (Launch.root k c a))
      (.imp (maximum R).neg (keep k pol c a (reach R)))) := by
  let S := sound R (checks k pol) (Launch.root k c a)
  let Γ := reach R :: ((maximum R).neg :: S :: Δ).map Formula.weaken
  have h : ArithmeticRow Γ S.weaken := .logical (.premise (.succ (.succ .zero)))
  have no : ArithmeticRow Γ (maximum R).neg.weaken := .logical (.premise (.succ .zero))
  unfold S at h
  rw [upSound,rootRise] at h
  rw [upNo] at no
  have next := progress (slot := slot) (b := .var 0) gt (.logical (.premise .zero)) no
  refine .impIntro (.impIntro (.allIntro (.impIntro ?_)))
  rw [reachNext]
  exact join gt (passesAt gt h next) next

def conclude (S T E K : Formula n) : ArithmeticRow []
    (.imp (.imp T K.neg) (.imp (.imp S (.imp E.neg K)) (.imp S (.imp T E)))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro
    (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))))))
  have bad : ArithmeticRow [E.neg,T,S,.imp S (.imp E.neg K),.imp T K.neg] K.neg :=
    .impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ .zero)))
  exact .impElim bad (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))) (.logical (.premise .zero)))

def five (q : Program 2) (g : Term n) (A B C D E : Formula (n+1)) :=
  Formula.conj (((((Inputs.passes q (fst (.var 0)) (rise g)).conj A).conj B).conj C).conj D) E

def fiveSound (q : Program 2) (g : Term n) (A B C D E : Formula (n+1)) :
    ArithmeticRow Δ (sound (five q g A B C D E) q g) :=
  .allIntro (.impIntro (.conjLeft (.conjLeft (.conjLeft (.conjLeft (.conjLeft
    (.logical (.premise .zero))))))))

end Register

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
