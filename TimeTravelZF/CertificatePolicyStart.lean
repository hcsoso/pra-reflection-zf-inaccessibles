import TimeTravelZF.CertificateParameterProcedure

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

def secure (k : Nat) (g s : Term n) :=
  Batch.safe k (History.header g) (Generate.decode s)

theorem secureSub (σ : Fin n → Term m) (k : Nat) (g s : Term n) :
    (secure k g s).subst σ = secure k (g.subst σ) (s.subst σ) := by
  simp only [secure,Batch.safe,Formula.subst,subReady,subHeader,subRow,
    History.header,Generate.decode,Prefix.Check.stateSubst]
  subst_formulas History.dots0 History.graph0 History.marks0 History.fuel0 History.pin0
    chargedBody fst snd plus

def foundation (k : Nat) (c a s : Term n) :=
  let g := Launch.root k c a
  Formula.imp (.eq s (.unary (firstRow k) g)) (secure k g s)

def foundationProof (k : Nat) (c a s : Term n) : Proof [] (foundation k c a s) := by
  let g := Launch.root k c a
  let E := Formula.eq s (.unary (firstRow k) g)
  have h : Proof [E] E := .logical (.premise .zero)
  have e := h.eqTrans (recBase g (firstRow k) (Batch.Mixed.tick k (.zero 3))).symmEq
  have seed := Restart.transport (matched e) (.refl _) (start k (.zero 3) c a)
  have bank := Proof.conjRight (Proof.conjRight (Proof.conjRight seed))
  have anchor := Proof.conjRight (Proof.conjRight (Proof.conjRight bank))
  exact .impIntro (.conjIntro (.conjLeft seed) (.conjLeft anchor))

def startSchema (k : Nat) : Formula 3 := foundation k (.var 0) (.var 1) (.var 2)

def startInstance (lt : Slot.formulaPeak (startSchema k) < slot.arity)
    (c a s : Term n) : Procedure slot Δ (foundation k c a s) := by
  have h : Procedure slot Δ ((startSchema k).subst (triple c a s)) :=
    .fixed _ (foundationProof k _ _ _) lt
  simp only [startSchema,foundation,Formula.subst,secureSub,Term.subst_unary,rootSub,Term.subst] at h
  exact h

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
