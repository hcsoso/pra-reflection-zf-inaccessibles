import TimeTravelZF.CertificatePolicyPass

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

open Arithmetic.Certificate.Parameter.Gates (tests)

def testAt (k : Nat) (pol : Program 3) (g i : Term n) :=
  Batch.Mixed.guard k (fst g) (reg k pol g i) (instruction k pol g i)

def guardAt (gt : 3 < slot.arity) (h : Procedure slot Δ (Inputs.ok (checks k pol) idx g)) :
    Procedure slot Δ (testAt k pol g idx) := by
  let D : Formula 2 := testAt k pol (.var 1) (.var 0)
  have free : QuantifierFree D := by
    repeat first | apply QuantifierFree.imp | apply QuantifierFree.conj |
      apply QuantifierFree.eq | apply QuantifierFree.falsum
  have p := Arithmetic.Certificate.Parameter.Gates.read gt (History.args idx g) free h
  simp only [D,testAt,guardSub,instruction,reg,fst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst] at p
  exact p

structure Room (k : Nat) (slot : Slot 2) : Prop where
  wide : 3 < slot.arity
  seed : Slot.formulaPeak (startSchema k) < slot.arity
  move : Slot.formulaPeak (advanceSchema k) < slot.arity

def invariant (k : Nat) (pol : Program 3) (c a i : Term n) :=
  let g := Launch.root k c a
  Formula.imp (Inputs.passes (checks k pol) i g) (secure k g (reg k pol g i))

theorem invariantFree (k : Nat) (pol : Program 3) (c a i : Term n) :
    QuantifierFree (invariant k pol c a i) :=
  .imp (.eq _ _) (.conj (.conj (.eq _ _) (Batch.free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))

theorem invariantSub (f : Fin n → Term m) (k : Nat) (pol : Program 3) (c a i : Term n) :
    (invariant k pol c a i).subst f =
      invariant k pol (c.subst f) (a.subst f) (i.subst f) := by
  simp only [invariant,Formula.subst,Inputs.passes,Inputs.bad,secureSub,reg,
    Term.subst_binary,Term.subst_zero,rootSub]

def inductionSafe (room : Room k slot) (pol : Program 3) (c a i : Term n) :
    Procedure slot Δ (invariant k pol c a i) := by
  let A := invariant k pol (rise c) (rise a) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (invariantFree _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,invariantSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (initialSecure room.wide room.seed pol c a)
    · simp only [A,atSuccessor,invariantSub,stepRise,Term.subst,Fin.cases_zero]
      let g := Launch.root k (rise c) (rise a)
      let B := Inputs.passes (checks k pol) (.unary .succ (.var 0)) g
      have both := tests room.wide (show Procedure slot (B :: A :: Δ.map Formula.weaken) B
        from .logical (.premise .zero))
      exact .impIntro (.impIntro (.conjLeft
        (advanceSecure (c := rise c) (a := rise a) (pol := pol) (idx := .var 0)
          room.wide room.move (guardAt room.wide both.conjRight)
          (.impElim (.logical (.premise (.succ .zero))) both.conjLeft))))
  simpa only [A,Formula.instantiate,invariantSub,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim i all

def securePath (room : Room k slot)
    (h : Procedure slot Δ (Inputs.passes (checks k pol) (.unary .succ idx) (Launch.root k c a))) :
    Procedure slot Δ (path k pol (Launch.amount c) (Launch.root k c a) idx) := by
  have both := tests room.wide h
  exact .conjRight (advanceSecure (c := c) (a := a) (pol := pol) (idx := idx)
    room.wide room.move (guardAt room.wide both.conjRight)
    (.impElim (inductionSafe room pol c a idx) both.conjLeft))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
