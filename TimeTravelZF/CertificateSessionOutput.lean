import TimeTravelZF.CertificateSessionSynchronize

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

namespace OutputRun

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun
variable {init : Program 1} {emit decide : Program 3} {i x y : Term n}


def result (k : Nat) (init : Program 1) (emit decide : Program 3) (g i x : Term n) :=
  let pol := taggedPolicy k init emit decide
  let v := reg k pol g
  Formula.conj (.eq (instruction k pol g i) (.ternary emit i (Travel.pair (v i) x) g))
    (.eq (taggedSaved k init emit decide g (.unary .succ i))
      (.ternary decide (Travel.pair i (v i)) (Travel.pair (v (.unary .succ i)) x) g))

def output (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (h : Procedure slot Δ (.eq (taggedSaved k init emit decide g i) x)) :
    Procedure slot Δ (result k init emit decide g i x) := by
  have e := sync (Δ := Δ) gt lt k init emit decide g i
  have send := Procedure.chainEq gt (.small gt (issued k init emit decide g i))
    (.mapThree gt emit (.small gt (.refl _))
      (.chainEq gt e (.binary gt .pairCode (.small gt (.refl _)) h)) (.small gt (.refl _)))
  have answer := Procedure.second lt (advance gt lt e)
  exact join gt send (.chainEq gt answer
    (.mapThree gt decide (.small gt (.refl _))
      (.binary gt .pairCode (.small gt (.refl _)) h) (.small gt (.refl _))))

def positiveLaw : Formula 3 :=
  Formula.imp (Formula.eq (.var 0) .zero).neg
    (.eq (.ternary .ifZero (.var 0) (.var 1) (.var 2)) (.var 2))

def positive (gt : 3 < slot.arity) (h : Procedure slot Δ (Formula.eq x .zero).neg)
    (y z : Term n) : Procedure slot Δ (.eq (.ternary .ifZero x y z) z) := by
  have small : Slot.formulaPeak positiveLaw < 4 := by decide
  have p : Proof [] positiveLaw := .impIntro
    ((mapThree .ifZero (.impElim (zeroCases _) (.logical (.premise .zero)))
      (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  let f := triple x y z
  have law : Procedure slot Δ (positiveLaw.subst f) := .fixed f p (Nat.lt_of_lt_of_le small gt)
  simp only [positiveLaw,Formula.neg,Formula.subst,Term.subst_ternary,Term.subst_zero,Term.subst] at law
  exact law.impElim h

end OutputRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
