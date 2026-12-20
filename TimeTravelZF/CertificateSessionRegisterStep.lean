import TimeTravelZF.CertificateSessionComposition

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

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun, program → taggedProgram
variable {init : Program 1} {emit decide : Program 3} {i x y : Term n}


def splitAt (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  Formula.eq (taggedRun k init emit decide g i)
    (Travel.pair (reg k (taggedPolicy k init emit decide) g i)
      (taggedSaved k init emit decide g i))

def initialPair (k : Nat) (init : Program 1) (emit decide : Program 3) (g : Term n) :
    ArithmeticRow Δ (.eq (taggedRun k init emit decide g .zero)
      (Travel.pair (reg k (taggedPolicy k init emit decide) g .zero) (.unary init g))) := by
  let args : Fin 1 → Term n := Fin.cases g Fin.elim0
  let pol := taggedPolicy k init emit decide
  have r : ArithmeticRow Δ (.eq (reg k pol g .zero) (.unary (firstRow k) g)) :=
    ⟨recBase g (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩
  have h : ArithmeticRow Δ (.eq (taggedRun k init emit decide g .zero)
      (.app (pairCode.apply₂ (firstRow k) init) args)) :=
    ⟨recBase g _ _,fun _ _ => trivial⟩
  exact h.eqTrans (.binaryApp (σ := args) (p := firstRow k) (u := init) .pairCode r.symmEq (.refl _))

def issued (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :
    ArithmeticRow Δ (.eq (instruction k (taggedPolicy k init emit decide) g i)
      (.ternary emit i (taggedRun k init emit decide g i) g)) := by
  let ys := triple i (reg k (taggedPolicy k init emit decide) g i) g
  exact .ternaryApp emit (.project ys 0)
    (.binaryApp (taggedProgram k init emit decide) (.project ys 0) (.project ys 2)) (.project ys 2)

def update (k : Nat) (emit : Program 3) :=
  (Batch.Mixed.machine k).apply₃ (Program.leftCode.apply₁ (.proj 2))
    (Program.leftCode.apply₁ (.proj 1)) emit

def registerStep (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (e : Procedure slot Δ (splitAt k init emit decide g i)) :
    Procedure slot Δ (.eq (.ternary (update k emit) i (taggedRun k init emit decide g i) g)
      (reg k (taggedPolicy k init emit decide) g (.unary .succ i))) := by
  let pol := taggedPolicy k init emit decide
  let ys := triple i (taggedRun k init emit decide g i) g
  have first : Procedure slot Δ (.eq (.app (Program.leftCode.apply₁ (.proj 1)) ys)
      (reg k pol g i)) :=
    .chainEq gt (.small gt (.unaryApp .leftCode (.project ys 1))) (.first lt e)
  exact .chainEq gt (.applyThree gt (Batch.Mixed.machine k)
    (.small gt (.unaryApp .leftCode (.project ys 2))) first
    (.small gt (issued k init emit decide g i).symmEq))
    (.small gt (stepRegister k pol g i).symmEq)

end OutputRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
