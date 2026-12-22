import TimeTravelZF.CertificateSessionMinimumSeedFallbackPrice
import TimeTravelZF.CertificateVaryingTest
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
open Program Stopping PRLogic PRA Parameter Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session Dynamic.Session.MinimumBody
open Opaque (Codes Tail source fuelWidth opened plug)
open AmbientData.FramePack (readSlot)
open TreeScan.Travel.Inputs
open AddressCode (ctxCode)
open Dynamic.Session.PhysicalLaunch.Switch (Same)
open Slot (peak packedCost)
open Pattern (eval)
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option pp.maxSteps 110

open TreeScan.Orient

def isCode (B : Aux.F) : Program 2 := equalP (.proj 0) (constNat 2 (formulaCode B))

def patch (k : Nat) (base : Program 2) : Aux.Ctx → Program 2
  | [] => base
  | B::L => ifOne (isCode B) (priceProgram k B) (patch k base L)

theorem isCodeEval (A B : Aux.F) (p : Nat) :
    (isCode B).eval (two (formulaCode A) p) = 1 ↔ A = B := by
  rw [isCode,eval_equalP,eval_constNat]
  exact Varying.formInj A B

theorem patchEval (k : Nat) (base : Program 2)
    (e : ∀ (A : Aux.F) (f : Program 1),
      base.eval (two (formulaCode A) (Arithmetic.Certificate.program f)) =
        Arithmetic.Certificate.program (source {model k with fuel := f} A).next)
    (L : Aux.Ctx) (A : Aux.F) (f : Program 1) :
    (patch k base L).eval (two (formulaCode A) (Arithmetic.Certificate.program f)) =
      Arithmetic.Certificate.program (source {model k with fuel := f} A).next := by
  induction L with
  | nil => exact e A f
  | cons B L ih =>
    rw [patch,eval_ifOne]
    split
    · rename_i t
      have e := (isCodeEval A B _).mp t
      subst B
      exact priceEval k A f
    · exact ih

def patchAt (k : Nat) (base : Program 2) (L : Aux.Ctx) (A : Aux.F) (a : A ∈ L) (p : Term 2) :
    Proof [] (.eq (.binary (patch k base L) (.numeral (formulaCode A)) p)
      (.binary (priceProgram k A) (.numeral (formulaCode A)) p)) := by
  match L with
  | [] => exact False.elim (List.not_mem_nil a)
  | B::L =>
    let σ := slots (.numeral (formulaCode A)) p
    have e : Proof [] (.eq (.app (.proj 0) σ) (.numeral (formulaCode A))) := .equation (.proj 0 σ)
    by_cases h : formulaCode A = formulaCode B
    · have t := (Varying.formInj A B).mp h
      subst B
      exact selectYes (equalYes e (constantAt _ σ)) (.refl _)
    · have t := mt (Varying.formInj A B).mpr h
      exact selectNo (equalNo e (constantAt _ σ) (TreeScan.Travel.Anchor.distinct _ _ h))
        (patchAt k base L A ((List.mem_cons.mp a).resolve_left t) p)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
