import TimeTravelZF.CertificateCloseSession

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

def crossing (k : Nat) (c a r z s : Term n) :=
  let g := Launch.root k c a
  let t := (Generate.decode r).tape
  let u := (Generate.decode s).tape
  Formula.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z))
    (.imp (Batch.Mixed.guard k (fst g) r z)
      (.imp (secure k g r)
        (Launch.appended k t u)))

def crossingProof (k : Nat) (c a r z s : Term n) : Proof [] (crossing k c a r z s) := by
  let g := Launch.root k c a
  let Γ := [secure k g r, Batch.Mixed.guard k (fst g) r z,
    Formula.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z)]
  have out : Proof Γ (.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z)) :=
    .logical (.premise (.succ (.succ .zero)))
  have prev : Proof Γ (secure k g r) := .logical (.premise .zero)
  have next := Batch.Mixed.advanceWord (out.eqTrans (Batch.Mixed.machineEq _ _ _ _))
    (.logical (.premise (.succ .zero))) prev
  exact .impIntro (.impIntro (.impIntro (.conjRight next)))

def schema (k : Nat) : Formula 5 :=
  crossing k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

theorem fits (room : Room k slot) : Slot.formulaPeak (schema k) < slot.arity := by
  have h := room.move
  unfold advanceSchema Guarded.crossing at h
  have left {A B : Formula 5} (p : Slot.formulaPeak (.imp A B) < slot.arity) :
      Slot.formulaPeak A < slot.arity := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) p
  have right {A B : Formula 5} (p : Slot.formulaPeak (.imp A B) < slot.arity) :
      Slot.formulaPeak B < slot.arity := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) p
  have short : Slot.formulaPeak (Launch.appended 0
      (Generate.decode (.var (n := 5) 2)).tape (Generate.decode (.var 4)).tape) < 4 := by decide
  unfold schema crossing
  exact Nat.max_lt.mpr ⟨left h, Nat.max_lt.mpr ⟨left (right h),
    Nat.max_lt.mpr ⟨left (right (right h)), Nat.lt_of_lt_of_le short room.wide⟩⟩⟩

def advanceInstance (lt : Slot.formulaPeak (schema k) < slot.arity)
    (c a r z s : Term n) : Procedure slot Δ (crossing k c a r z s) := by
  let f : Fin 5 → Term n := Fin.cases c (Fin.cases a (triple r z s))
  have h : Procedure slot Δ ((schema k).subst f) :=
    .fixed f (crossingProof k _ _ _ _ _) lt
  simp only [schema,crossing,Launch.appended,Script.Scan.hd,Formula.subst,guardSub,secureSub,Term.subst_ternary,
    Term.subst_binary,Generate.decode,fst,snd,
    Term.subst_unary,rootSub,Term.subst] at h
  exact h


def appendedAt (room : Room k slot)
    (h : Procedure slot Δ (Inputs.passes (checks k pol) (.unary .succ idx) (Launch.root k c a))) :
    let x := Launch.root k c a
    Procedure slot Δ (Launch.appended k (tapeAt k pol x idx) (tapeAt k pol x (.unary .succ idx))) := by
  have both := Arithmetic.Certificate.Parameter.Gates.tests room.wide h
  let x := Launch.root k c a
  have law := advanceInstance (Δ := Δ) (fits room) c a (reg k pol x idx)
    (instruction k pol x idx) (reg k pol x (.unary .succ idx))
  exact ((law.impElim (.small room.wide (stepRegister k pol x idx))).impElim
    (guardAt room.wide both.conjRight)).impElim
    ((inductionSafe room pol c a idx).impElim both.conjLeft)

end Distance
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
