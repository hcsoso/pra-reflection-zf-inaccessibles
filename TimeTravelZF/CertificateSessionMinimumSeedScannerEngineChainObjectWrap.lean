import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectPreserve
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

open PathFold.Packed PRA.Specialize
open Arity (wrap baseEq nextEq)
variable {i : Term n}
theorem subValid {j : Nat} (σ : Fin n → Term j) :
    (valid w x).subst σ = valid (w.subst σ) (x.subst σ) := by
  simp only [valid,Bounds.valid,fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one]

def close (w i x : Term n) := Formula.imp (valid w x)
  (.imp (Internal.lower w i) (valid (.binary .sub w i) (Arity.wrap 10 i x)))

def closeStart (w x : Term n) : Proof Δ (close w .zero x) :=
  .impIntro (.impIntro (move (Arity.baseEq _ _) (widen (subZero w).symmEq (.logical (.premise (.succ .zero))))))

def closeStep (h : Proof Δ (close w i x)) : Proof Δ (close w (.unary .succ i) x) := by
  let H := Internal.lower w (.unary .succ i)
  let K := valid w x
  have a : Proof (H :: K :: Δ) H := assumeEq
  have p := ((PRA.under H (PRA.under K h)).impElim (.logical (.premise (.succ .zero)))).impElim (withinPrev a)
  exact .impIntro (.impIntro (move (Arity.nextEq _ _ _) (bind (widen (posDiff a) p))))

def closeAll (w i x : Term n) : Proof Δ (close w i x) := by
  let A := close (rise w) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.imp (.eq _ _) .falsum))) ?_ ?_
    · simp only [A,close,Arity.wrap,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact closeStart _ _
    · simp only [A,close,Arity.wrap,subValid,Internal.lower,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (closeStep (w := rise w) (x := rise x) (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,close,Arity.wrap,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def sealed (h : Proof Δ (valid w x)) : Proof Δ (valid .zero (Arity.wrap 10 w x)) :=
  widen (Numerics.Eval.Closed.self w) (((closeAll _ _ _).impElim h).impElim (withinSelf _))
def opened (h : Proof Δ (valid w x)) (lt : Proof Δ (Internal.lower w i)) :
    Proof Δ (valid w (Arity.Rename.rn (Arity.wrap 10 i x) .zero i)) :=
  widen ((addComm _ _).eqTrans lt) (Shifts.scope i (((closeAll _ _ _).impElim h).impElim lt))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
