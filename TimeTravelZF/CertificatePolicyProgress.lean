import TimeTravelZF.CertificatePolicyRegisterBound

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

theorem reachNext (R : Formula (n+1)) :
    atSuccessor (reach R) = above (upR R) (.unary .succ (.var 0)) := by
  rw [atSuccessor,reach,subAbove,freeSlot]
  let f : Fin (n+1) → Term (n+1) :=
    Fin.cases (.unary .succ (.var 0)) (fun i => .var i.succ)
  have eq : R.subst (lift (f ∘ Fin.succ)) = upR R := by
    unfold upR
    rw [← Formula.subst_var (R.rename _),Formula.subst_rename]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  rw [show (Fin.cases (.unary .succ (.var 0)) (fun i : Fin n => Term.var i.succ)) = f from rfl,eq]
  rfl

def increase {Γ : List (Formula (n+1))} (h : ArithmeticRow Γ R)
    (no : ArithmeticRow Γ (maximum R).neg.weaken) :
    ArithmeticRow Γ (above (upR R) (.unary .succ (fst (.var 0)))) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd
    (.impElim (.under _ no) (.exIntro (.var 0) ?_))))
  change ArithmeticRow _ (((last R).rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0))
  rw [Formula.open_fresh]
  exact .conjIntro (.under _ h) (.logical (.premise .zero))

def shift (gt : 3 < slot.arity) (R : Formula (n+1)) (x y : Term n) :
    Procedure slot Δ (.imp (Internal.lower x y) (.imp (above R (.unary .succ x))
      (above R (.unary .succ y)))) := by
  let Γ := above R (.unary .succ x) :: Internal.lower x y :: Δ
  let Ξ := witness R (.unary .succ x) :: Γ.map Formula.weaken
  have first : ArithmeticRow Ξ (witness R (.unary .succ x)) := .logical (.premise .zero)
  have bound : ArithmeticRow Ξ (Internal.lower x y).weaken := .logical (.premise (.succ (.succ .zero)))
  have e := first.conjRight
  simp only [Internal.lower,Formula.weaken,Formula.rename,Term.rename_binary] at bound
  simp only [rise,Term.rename_unary] at e
  refine .impIntro (.impIntro (.eliminate (.logical (.premise .zero))
    (.introduce gt (.var 0) ?_)))
  change Procedure slot Ξ (((witness R (.unary .succ y)).rename
    (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0))
  rw [Formula.open_fresh]
  unfold witness
  simp only [rise,Term.rename_unary]
  exact join gt (.small gt first.conjLeft)
    (.impElim (.impElim (.shiftBound gt (fst (.var 0)) (rise x) (rise y)) (.small gt e))
      (.small gt bound))

def progress (gt : 3 < slot.arity) (h : Procedure slot Δ (above R b))
    (no : ArithmeticRow Δ (maximum R).neg) :
    Procedure slot Δ (above R (.unary .succ b)) := by
  have lemma₁ : Procedure slot Δ (.imp (maximum R).neg
      (.imp (above R b) (above R (.unary .succ b)))) := by
    let Γ := above R b :: (maximum R).neg :: Δ
    let Ξ := witness R b :: Γ.map Formula.weaken
    have first : ArithmeticRow Ξ (witness R b) := .logical (.premise .zero)
    have deny : ArithmeticRow Ξ (maximum R).neg.weaken := .logical (.premise (.succ (.succ .zero)))
    refine .impIntro (.impIntro (.eliminate (.logical (.premise .zero)) ?_))
    rw [upAbove]
    simp only [rise,Term.rename_unary]
    exact .impElim (.impElim (shift gt (upR R) (fst (.var 0)) (rise b))
      (.small gt first.conjRight)) (.small gt (increase first.conjLeft deny))
  exact .impElim (.impElim lemma₁ (.small gt no)) h

end Register

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
