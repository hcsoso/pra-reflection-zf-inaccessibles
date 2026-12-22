import TimeTravelZF.CertificateSessionMinimumSeedScannerBundle
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
import TimeTravelZF.CertificateSessionMinimumSeedScannerSafe

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
namespace Safe

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Ambient Row)


open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)

namespace Lift
variable {x y a b c w g i p l N e : Term n}
variable (q : Program 3)

def init (w g a b c : Term n) :=
  Formula.conj (envOk w g)
    (.conj (expression w a) (.conj (expression w b) (expression w c)))

def rowAt (i N e w g a b c p : Term n) :=
  Assembly.checked p w g (hit (value q i N e) a b c)

def step (j p i N e w g a b c : Term n) :=
  Formula.conj (init w g a b c) (rowAt q (.binary .add j i) N e w g a b c p)

def stepInput :=
  step q (.var (n := 11) 0) (.var 1) (.var 3) (.var 4) (.var 5)
    (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def next {j : Term n} (h : Proof Δ (step q j p i N e w g a b c)) :
    Row Δ w g (hit (value q (.binary .add (.unary .succ j) i) N e) a b c) := by
  let u := Term.binary .add j i
  have t := h.conjLeft
  let r : Row Δ w g (hit (value q u N e) a b c) := ⟨_,h.conjRight⟩
  let h₁ := Bundle.liftRight t.conjLeft (RootCode.guardThreeOk (.ternary encoded N e u))
    (valid q u N e) t.conjRight.conjLeft t.conjRight.conjRight.conjLeft t.conjRight.conjRight.conjRight r
  have eq := (mapThree (build q) (succAdd (Δ := Δ) j i) (.refl N) (.refl e)).eqTrans (nextEq q u N e)
  exact h₁.cast (Bundle.mapHit eq.symmEq (.refl _) (.refl _) (.refl _))

def rule := next q (show Proof [stepInput q] (stepInput q) from .logical (.premise .zero))

def params (p i N e w g a b c : Term n) : Fin 9 → Term n :=
  Fin.cases p (Fin.cases i (Fin.cases N (Fin.cases e (Fin.cases w
      (Fin.cases g (args3 a b c))))))

def builder (i N e w g a b c l p : Term n) :=
  Term.app (.recNat (.proj (n := 9) 0) (rule q).programOf)
    (Fin.cases l (params p i N e w g a b c))

theorem subBuild (σ : Fin n → Term m) :
    (builder q i N e w g a b c l p).subst σ =
      builder q (i.subst σ) (N.subst σ) (e.subst σ) (w.subst σ) (g.subst σ)
        (a.subst σ) (b.subst σ) (c.subst σ) (l.subst σ) (p.subst σ) := by
  unfold builder
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun a => Fin.elim0 a)))))))))) j <;> rfl

theorem subStep (σ : Fin n → Term m) :
    (step q l p i N e w g a b c).subst σ =
      step q (l.subst σ) (p.subst σ) (i.subst σ) (N.subst σ) (e.subst σ) (w.subst σ)
        (g.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) := by
  simp only [step,init,rowAt,envOk,expression,Assembly.checked,seq,cons,Bundle.subHit,value,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one]

def running (i N e w g a b c l p : Term n) :=
  step q l (builder q i N e w g a b c l p) i N e w g a b c

def beginAt (h : Proof Δ (step q .zero p i N e w g a b c)) :
    Proof Δ (running q i N e w g a b c .zero p) := by
  let σ := params p i N e w g a b c
  have eq : Proof Δ (.eq (builder q i N e w g a b c .zero p) p) :=
    Proof.eqTrans (.equation (.recZero (.proj 0) (rule q).programOf σ)) (.equation (.proj 0 σ))
  exact .conjIntro h.conjLeft ((mapOne (course Base.proofStep) eq).eqTrans h.conjRight)

def moveAt (h : Proof Δ (running q i N e w g a b c l p)) :
    Proof Δ (running q i N e w g a b c (.unary .succ l) p) := by
  let σ := params p i N e w g a b c
  let ρ : Fin 11 → Term n := Fin.cases l (Fin.cases (builder q i N e w g a b c l p) σ)
  have v : Proof Δ ((stepInput q).subst ρ) := by
    rw [stepInput,subStep]
    exact h
  have out := (rule q).runAt ρ v
  simp only [Bundle.subHit,value,Term.subst_ternary,Term.subst_binary,Term.subst_unary] at out
  exact .conjIntro h.conjLeft
    ((mapOne (course Base.proofStep) (Proof.equation (.recSucc (.proj 0) (rule q).programOf σ l))).eqTrans out)

def success (l : Term n) : Proof Δ (.imp (step q .zero p i N e w g a b c)
    (running q i N e w g a b c l p)) := by
  let A := Formula.imp (step q .zero (rise p) (rise i) (rise N) (rise e)
    (rise w) (rise g) (rise a) (rise b) (rise c))
    (running q (rise i) (rise N) (rise e) (rise w) (rise g) (rise a) (rise b) (rise c) (.var 0) (rise p))
  have h : Proof Δ (.all A) := by
    refine .induction A ?_ ?_ ?_
    · have t (s : Term (n+1)) : QuantifierFree
          (step q s (rise p) (rise i) (rise N) (rise e) (rise w) (rise g) (rise a) (rise b) (rise c)) :=
        .conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) (.eq _ _)
      exact .imp (t _) (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) (.eq _ _))
    · simp only [A,running,Formula.instantiate,Formula.subst,subStep,subBuild,dropRise,Term.subst_zero,
        Term.subst,Fin.cases_zero]
      exact .impIntro (beginAt q (.logical (.premise .zero)))
    · simp only [A,running,atSuccessor,Formula.subst,subStep,subBuild,stepRise,Term.subst_zero,
        Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (moveAt q (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,running,Formula.instantiate,Formula.subst,subStep,subBuild,dropRise,Term.subst_zero,
    Term.subst,Fin.cases_zero] using Proof.allElim l h

def extendAt (l : Term n) (ctx : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (r : Row Δ w g (hit (value q i N e) a b c)) :
    Row Δ w g (hit (value q (.binary .add l i) N e) a b c) := by
  have eq := mapThree (build q) (zeroAdd (Δ := Δ) i) (Proof.refl N) (Proof.refl e)
  let t := r.cast (Bundle.mapHit eq.symmEq (.refl _) (.refl _) (.refl _))
  have h : Proof Δ (step q .zero t.code i N e w g a b c) :=
    .conjIntro (.conjIntro ctx (.conjIntro ha (.conjIntro hb hc))) t.check
  exact ⟨_,((success q l).impElim h).conjRight⟩

def bottom (N e : Term n) (ctx : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (r : Row Δ w g (hit (.numeral (program q)) a b c)) :
    Row Δ w g (hit (value q N N e) a b c) := by
  let t := r.cast (Bundle.mapHit (zeroEq q N e).symmEq (.refl _) (.refl _) (.refl _))
  have eq := mapThree (build q) (addZero (Δ := Δ) N) (Proof.refl N) (Proof.refl e)
  exact (extendAt q N ctx ha hb hc t).cast (Bundle.mapHit eq (.refl _) (.refl _) (.refl _))

end Lift
end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
