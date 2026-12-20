import TimeTravelZF.CertificateSessionPulseFilter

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


namespace Positive
def presentLog (s : Term n) := Clocked.atBoard (Generate.decode s)

theorem presentSub (σ : Fin n → Term m) (s : Term n) :
    (presentLog s).subst σ = presentLog (s.subst σ) := by
  unfold presentLog Clocked.atBoard
  (subst_formulas Inputs.inRange)
  all_goals simp only [Generate.decode,fst,snd,Term.subst_unary]

def baseLaw (k : Nat) (c a s : Term n) :=
  Formula.imp (.eq s (.unary (firstRow k) (Launch.root k c a))) (presentLog s)

def baseProof (k : Nat) (c a s : Term n) : Proof [] (baseLaw k c a s) := by
  let g := Launch.root k c a
  let E := Formula.eq s (.unary (firstRow k) g)
  have h : Proof [E] E := .logical (.premise .zero)
  have e := h.eqTrans (recBase g (firstRow k) (Batch.Mixed.tick k (.zero 3))).symmEq
  have seed := Restart.transport (matched e) (.refl _) (start k (.zero 3) c a)
  iterate 7 replace seed := Proof.conjRight seed
  exact .impIntro (.conjLeft seed)

def baseSchema (k : Nat) : Formula 3 := baseLaw k (.var 0) (.var 1) (.var 2)

def initial (gt : 3 < slot.arity) (lt : Slot.formulaPeak (baseSchema k) < slot.arity)
    (pol : Program 3) (c a : Term n) :
    Procedure slot Δ (presentLog (reg k pol (Launch.root k c a) .zero)) := by
  let g := Launch.root k c a
  let s := reg k pol g .zero
  have h : Procedure slot Δ ((baseSchema k).subst (triple c a s)) :=
    .fixed _ (baseProof k _ _ _) lt
  simp only [baseSchema,baseLaw,Formula.subst,presentSub,Term.subst_unary,rootSub,Term.subst] at h
  exact h.impElim (.small gt ⟨recBase _ (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩)

def stepLaw (k : Nat) (g r z s : Term n) :=
  Formula.imp (.eq s (.ternary (Batch.Mixed.machine k) (fst g) r z))
    (.imp (Batch.Mixed.guard k (fst g) r z) (.imp (presentLog r) (presentLog s)))

def stepProof (k : Nat) (g r z s : Term n) : Proof [] (stepLaw k g r z s) := by
  refine .impIntro (.impIntro (.impIntro (Clocked.advanceWord (k := k) (a := fst g)
    (v := r) (z := z) ?_ (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  exact Proof.eqTrans (.logical (.premise (.succ (.succ .zero)))) (Batch.Mixed.machineEq _ _ _ _)

def stepSchema (k : Nat) : Formula 4 := stepLaw k (.var 0) (.var 1) (.var 2) (.var 3)

def next (gt : 3 < slot.arity) (lt : Slot.formulaPeak (stepSchema k) < slot.arity)
    (ok : Procedure slot Δ (testAt k pol g idx))
    (prev : Procedure slot Δ (presentLog (reg k pol g idx))) :
    Procedure slot Δ (presentLog (reg k pol g (.unary .succ idx))) := by
  let σ : Fin 4 → Term n := Fin.cases g (triple (reg k pol g idx) (instruction k pol g idx)
    (reg k pol g (.unary .succ idx)))
  have h : Procedure slot Δ ((stepSchema k).subst σ) := .fixed _ (stepProof k _ _ _ _) lt
  simp only [stepSchema,stepLaw,Formula.subst,presentSub,guardSub,fst,Term.subst_ternary,
    Term.subst_unary,Term.subst] at h
  exact ((h.impElim (.small gt (stepRegister k pol g idx))).impElim ok).impElim prev

structure Room (k : Nat) (slot : Slot 2) : Prop where
  wide : 3 < slot.arity
  seed : Slot.formulaPeak (baseSchema k) < slot.arity
  move : Slot.formulaPeak (stepSchema k) < slot.arity

def invariant (k : Nat) (pol : Program 3) (c a i : Term n) :=
  let g := Launch.root k c a
  Formula.imp (Inputs.passes (checks k pol) i g) (presentLog (reg k pol g i))

theorem invariantFree (k : Nat) (pol : Program 3) (c a i : Term n) :
    QuantifierFree (invariant k pol c a i) :=
  .imp (.eq _ _) (.eq _ _)

theorem invariantSub (f : Fin n → Term m) (k : Nat) (pol : Program 3) (c a i : Term n) :
    (invariant k pol c a i).subst f =
      invariant k pol (c.subst f) (a.subst f) (i.subst f) := by
  simp only [invariant,Formula.subst,Inputs.passes,Inputs.bad,presentSub,reg,
    Term.subst_binary,Term.subst_zero,rootSub]

def reached (room : Room k slot) (pol : Program 3) (c a i : Term n) :
    Procedure slot Δ (invariant k pol c a i) := by
  let A := invariant k pol (rise c) (rise a) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (invariantFree _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,invariantSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (initial room.wide room.seed pol c a)
    · simp only [A,atSuccessor,invariantSub,stepRise,Term.subst,Fin.cases_zero]
      let g := Launch.root k (rise c) (rise a)
      let B := Inputs.passes (checks k pol) (.unary .succ (.var 0)) g
      have both := tests room.wide (show Procedure slot (B :: A :: Δ.map Formula.weaken) B
        from .logical (.premise .zero))
      exact .impIntro (.impIntro
        (next (g := g) (pol := pol) (idx := .var 0)
          room.wide room.move (guardAt room.wide both.conjRight)
          (.impElim (.logical (.premise (.succ .zero))) both.conjLeft)))
  simpa only [A,Formula.instantiate,invariantSub,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim i all

end Positive
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
