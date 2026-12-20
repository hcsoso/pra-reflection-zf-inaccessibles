import TimeTravelZF.CertificateSessionAppend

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

namespace Distance


def startLaw : Formula 1 := History.extendsBy (.var 0) (.var 0) .zero

def start (gt : 3 < slot.arity) (x : Term n) :
    Procedure slot Δ (History.extendsBy x x .zero) := by
  have p : Proof [] startLaw := .conjIntro (dropZero _) (addZero _).symmEq
  have small : Slot.formulaPeak startLaw < 4 := by decide
  let f : Fin 1 → Term n := Fin.cases x Fin.elim0
  have r : Procedure slot Δ (startLaw.subst f) := .fixed f p (Nat.lt_of_lt_of_le small gt)
  simp only [startLaw,History.extendsBy,Formula.subst,plus,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst] at r
  exact r

def nextLaw : Formula 4 :=
  Formula.imp (History.extendsBy (.var 0) (.var 1) (.var 2))
    (.imp (Launch.appended 0 (.var 1) (.var 3))
      (History.extendsBy (.var 0) (.var 3) (.unary .succ (.var 2))))

def next (gt : 3 < slot.arity) {x t y : Term n}
    (old : Procedure slot Δ (History.extendsBy x t idx))
    (step : Procedure slot Δ (Launch.appended k t y)) :
    Procedure slot Δ (History.extendsBy x y (.unary .succ idx)) := by
  have p : Proof [] nextLaw := .impIntro (.impIntro
    (Restart.longer (k := 0) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have small : Slot.formulaPeak nextLaw < 4 := by decide
  let f : Fin 4 → Term n := Fin.cases x (triple t idx y)
  have r : Procedure slot Δ (nextLaw.subst f) := .fixed f p (Nat.lt_of_lt_of_le small gt)
  simp only [nextLaw,History.extendsBy,Launch.appended,Script.Scan.hd,Formula.subst,plus,Term.subst_binary,
    Term.subst_unary,Term.subst] at r
  exact (r.impElim old).impElim step

def span (k : Nat) (pol : Program 3) (c a i : Term n) :=
  let g := Launch.root k c a
  Formula.imp (Inputs.passes (checks k pol) i g)
    (History.extendsBy (tapeAt k pol g .zero) (tapeAt k pol g i) i)

theorem spanSub (f : Fin n → Term m) (k : Nat) (pol : Program 3) (c a i : Term n) :
    (span k pol c a i).subst f =
      span k pol (c.subst f) (a.subst f) (i.subst f) := by
  simp only [span,History.extendsBy,Formula.subst,Inputs.passes,Inputs.bad,plus,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,tapeSub,rootSub]

def inductionSpan (room : Room k slot) (pol : Program 3) (c a i : Term n) :
    Procedure slot Δ (span k pol c a i) := by
  let A := span k pol (rise c) (rise a) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,spanSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (start room.wide _)
    · simp only [A,atSuccessor,spanSub,stepRise,Term.subst,Fin.cases_zero]
      let g := Launch.root k (rise c) (rise a)
      let B := Inputs.passes (checks k pol) (.unary .succ (.var 0)) g
      have h : Procedure slot (B :: A :: Δ.map Formula.weaken) B := .logical (.premise .zero)
      have both := Arithmetic.Certificate.Parameter.Gates.tests room.wide h
      exact .impIntro (.impIntro (next room.wide
        (.impElim (.logical (.premise (.succ .zero))) both.conjLeft)
        (appendedAt room h)))
  simpa only [A,Formula.instantiate,spanSub,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim i all

end Distance
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
