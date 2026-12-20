import TimeTravelZF.CertificateSessionRegisterStep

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


def advance (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (e : Procedure slot Δ (splitAt k init emit decide g i)) :
    let v := reg k (taggedPolicy k init emit decide) g
    Procedure slot Δ (.eq (taggedRun k init emit decide g (.unary .succ i))
      (Travel.pair (v (.unary .succ i)) (.ternary decide (Travel.pair i (v i))
        (Travel.pair (v (.unary .succ i)) (taggedSaved k init emit decide g i)) g))) := by
  let pol := taggedPolicy k init emit decide
  let ys := triple i (taggedRun k init emit decide g i) g
  let f : Program 3 := Program.leftCode.apply₁ (.proj 1)
  let q : Program 3 := Program.rightCode.apply₁ (.proj 1)
  let u := update k emit
  let r := decide.apply₃ (Program.pairCode.apply₂ (.proj 0) f) (Program.pairCode.apply₂ u q) (.proj 2)
  have recEq : ArithmeticRow Δ (.eq (taggedRun k init emit decide g (.unary .succ i))
      (.app (Program.pairCode.apply₂ u r) ys)) :=
    ⟨recStep i g (Program.pairCode.apply₂ (firstRow k) init) (Program.pairCode.apply₂ u r),
      fun _ _ => trivial⟩
  have a : Procedure slot Δ (.eq (.app f ys) (reg k pol g i)) :=
    .chainEq gt (.small gt (.unaryApp .leftCode (.project ys 1))) (.first lt e)
  have b : Procedure slot Δ (.eq (.app q ys) (taggedSaved k init emit decide g i)) :=
    .small gt (.unaryApp .rightCode (.project ys 1))
  have next : Procedure slot Δ (.eq (.app u ys) (reg k pol g (.unary .succ i))) :=
    registerStep gt lt e
  exact .chainEq gt (.small gt recEq) (.applyTwo gt .pairCode next
    (.applyThree gt decide (.applyTwo gt .pairCode (.small gt (.project ys 0)) a)
      (.applyTwo gt .pairCode next b) (.small gt (.project ys 2))))

def pack (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (h : Procedure slot Δ (.eq x (Travel.pair y z))) :
    Procedure slot Δ (.eq x (Travel.pair y (snd x))) :=
  .chainEq gt h (.binary gt .pairCode (.small gt (.refl _)) (.symm gt (.second lt h)))

theorem splitSub (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (emit decide : Program 3) (g i : Term n) :
    (splitAt k init emit decide g i).subst σ =
      splitAt k init emit decide (g.subst σ) (i.subst σ) := by
  simp only [splitAt,taggedRun,reg,taggedSaved,Travel.pair,snd,Formula.subst,Term.subst_binary,Term.subst_unary]

def sync (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :
    Procedure slot Δ (splitAt k init emit decide g i) := by
  let claim := splitAt k init emit decide (rise g) (.var 0)
  have all : Procedure slot Δ (.all claim) := by
    refine .induction claim (.eq _ _) ?_ ?_
    · simp only [claim,Formula.instantiate,splitSub,dropRise,Term.subst,Fin.cases_zero]
      exact pack gt lt (.small gt (initialPair k init emit decide g))
    · simp only [claim,atSuccessor,splitSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (pack gt lt (advance (k := k) (init := init) (emit := emit)
        (decide := decide) (g := rise g) (i := .var 0) gt lt (.logical (.premise .zero))))
  simpa only [claim,Formula.instantiate,splitSub,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim i all

end OutputRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
