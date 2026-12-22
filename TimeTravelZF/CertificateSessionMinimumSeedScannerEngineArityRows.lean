import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArityPure
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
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

open PathFold.Packed PRA.Specialize
variable {i : Term n}
def link (k x : Term n) := Term.binary AuxCode.rows k x
def grow (w i x : Term n) := Formula.imp (valid w x) (.imp (Internal.lower w i) (valid w (link i x)))

def start (w x : Term n) : Proof Δ (grow w .zero x) := by
  have e := (recBase (Δ := Δ) x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans (.equation (.proj 0 _))
  exact .impIntro (.impIntro (move (PRA.under _ (PRA.under _ e)) (.logical (.premise (.succ .zero)))))

def advance (h : Proof Δ (grow w i x)) : Proof Δ (grow w (.unary .succ i) x) := by
  let H := Internal.lower w (.unary .succ i)
  let K := valid w x
  have a : Proof (H :: K :: Δ) H := assumeEq
  have p := ((PRA.under H (PRA.under K h)).impElim (.logical (.premise (.succ .zero)))).impElim (withinPrev a)
  let v := Scan.inputs i (link i x) x
  have e := (recStep (Δ := H :: K :: Δ) i x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp AuxCode.link _ _ v (.equation (.proj 0 v)) (.equation (.proj 1 v)))
  exact .impIntro (.impIntro (move e (joined (rep (link i x) a)
    (move (.equation (.proj 1 (slots i (link i x)))) p))))

theorem subValid {j : Nat} (σ : Fin n → Term j) :
    (valid w x).subst σ = valid (w.subst σ) (x.subst σ) := by
  simp only [valid,Bounds.valid,fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,Term.subst_one]

def growAll (w i x : Term n) : Proof Δ (grow w i x) := by
  let A := grow (rise w) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.imp (.eq _ _) .falsum))) ?_ ?_
    · simp only [A,grow,link,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact start _ _
    · simp only [A,grow,link,subValid,Internal.lower,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (w := rise w) (x := rise x) (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,grow,link,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def body (ok : Proof Δ (Uniform.admissible m x)) : Proof Δ (valid m (.binary AuxCode.body m x)) :=
  move (binaryComp AuxCode.rows _ _ (slots m x) (.equation (.proj 0 _)) (.refl _))
    (((growAll _ _ _).impElim (payload ok)).impElim (withinSelf m))

def wrap (j : Nat) (i x : Term n) := Term.binary (AuxCode.wrap j) i x
def baseEq (j : Nat) (x : Term n) : Proof Δ (.eq (wrap j .zero x) x) :=
  (recBase x (.proj 0) (nodeCode.apply₂ (constNat 3 j) (.proj 1))).eqTrans (.equation (.proj 0 _))

def nextEq (j : Nat) (i x : Term n) : Proof Δ (.eq (wrap j (.unary .succ i) x)
    (cons (.numeral j) (wrap j i x))) := by
  let v := Scan.inputs i (wrap j i x) x
  exact (recStep i x (.proj 0) (nodeCode.apply₂ (constNat 3 j) (.proj 1))).eqTrans
    (binaryComp .nodeCode _ _ v (constantAt j v) (.equation (.proj 1 v)))

def objectStep (h : Proof Δ (.eq (count (wrap 10 i x)) (count x))) :
    Proof Δ (.eq (count (wrap 10 (.unary .succ i) x)) (count x)) :=
  (mapOne code (nextEq 10 i x)).eqTrans ((obj _).eqTrans h)

def objects (i x : Term n) : Proof Δ (.eq (count (wrap 10 i x)) (count x)) := by
  let A := Formula.eq (count (wrap 10 (.var 0) (rise x))) (count (rise x))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,count,wrap,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
        dropRise,Term.subst,Fin.cases_zero]
      exact mapOne code (baseEq 10 _)
    · simp only [A,count,wrap,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (objectStep (i := .var 0) (x := rise x) (.logical (.premise .zero)))
  simpa only [A,count,wrap,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def base (ok : Proof Δ (Uniform.admissible m x)) : Proof Δ (valid m (.binary AuxCode.base m x)) :=
  move (binaryComp (AuxCode.wrap 10) _ _ (slots m x) (unaryComp .succ _ _ (.equation (.proj 0 _))) (.refl _))
    (Bounds.transport (objects _ _).symmEq (body ok))

def close (w i x : Term n) := Formula.imp (valid w x)
  (.imp (Internal.lower w i) (valid (.binary .sub w i) (wrap 11 i x)))

def closeStart (w x : Term n) : Proof Δ (close w .zero x) :=
  .impIntro (.impIntro (move (baseEq _ _) (widen (subZero w).symmEq (.logical (.premise (.succ .zero))))))

def closeStep (h : Proof Δ (close w i x)) : Proof Δ (close w (.unary .succ i) x) := by
  let H := Internal.lower w (.unary .succ i)
  let K := valid w x
  have a : Proof (H :: K :: Δ) H := assumeEq
  have p := ((PRA.under H (PRA.under K h)).impElim (.logical (.premise (.succ .zero)))).impElim (withinPrev a)
  exact .impIntro (.impIntro (move (nextEq _ _ _) (bind (widen (posDiff a) p))))

def closeAll (w i x : Term n) : Proof Δ (close w i x) := by
  let A := close (rise w) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.imp (.eq _ _) .falsum))) ?_ ?_
    · simp only [A,close,wrap,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact closeStart _ _
    · simp only [A,close,wrap,subValid,Internal.lower,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (closeStep (w := rise w) (x := rise x) (i := .var 0) (.logical (.premise .zero)))
  simpa only [A,close,wrap,subValid,Internal.lower,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
