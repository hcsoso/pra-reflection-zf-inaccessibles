import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupMachine
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

open TreeScan.Travel.Inputs.Test (termEq)
variable {k : Nat}

variable (scan : Bool) {e : Term (n+1)} {s : Term n}
def law (R : Program (k+1)) (v : Fin k → Term n) (i g u d b c t p : Term n) :=
  Formula.imp (start g u d b c t p) (.imp (Internal.lower d i)
    (Assembly.checked (runAt R v i) (.unary .succ d) g (target scan u d b c t i)))

theorem subLaw {R : Program (k+1)} {v : Fin k → Term n} (σ : Fin n → Term m) :
    (law scan R v i g u d b c t p).subst σ =
      law scan R (fun j => (v j).subst σ) (i.subst σ) (g.subst σ) (u.subst σ) (d.subst σ)
        (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  simp only [law,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,subRun,
    Formula.subst,Term.subst_binary,Term.subst_unary]

def beginAt (h : Proof Δ (Assembly.checked s (.unary .succ d) g (target scan u d b c t .zero))) :
    Proof Δ (law scan (machine scan s g u d b c t p e) Term.var .zero g u d b c t p) :=
  .impIntro (.impIntro (PRA.under _ (PRA.under _
    ((mapOne (course Base.proofStep) (runZero scan)).eqTrans h))))

def feed (Δ : List (Formula n)) (g d b c : Term n) :=
  Row (Internal.lower (rise d) (.unary .succ (.var 0)) :: Δ.map Formula.weaken)
    (.unary .succ (rise d)) (rise g) (supply scan (rise d) (rise b) (rise c) (.var 0))

def moveAt (r : feed scan Δ g d b c) :
    let R := machine scan s g u d b c t p r.code
    let v := fun j : Fin n => Term.var j.succ
    let A := fun i => law scan R v i (rise g) (rise u) (rise d) (rise b) (rise c) (rise t) (rise p)
    Proof (Δ.map Formula.weaken) (.imp (A (.var 0)) (A (.unary .succ (.var 0)))) := by
  intro R v A
  let H := start (rise g) (rise u) (rise d) (rise b) (rise c) (rise t) (rise p)
  let L := Internal.lower (rise d) (.unary .succ (.var 0))
  let Ω := L :: H :: A (.var 0) :: Δ.map Formula.weaken
  let y := runAt R v (.var 0)
  let ρ := args (.var 0) y (rise g) (rise u) (rise d) (rise b) (rise c) (rise t) (rise p) r.code
  have ok : Proof Ω H := .logical (.premise (.succ .zero))
  have lt : Proof Ω L := assumeEq
  have prev : Proof Ω (A (.var 0)) := .logical (.premise (.succ (.succ .zero)))
  have side := (PRA.under L (PRA.under H (PRA.under (A (.var 0)) (Proof.impIntro r.check)))).impElim lt
  have v₀ : Proof Ω ((stepInput scan).subst ρ) := by
    rw [stepInput,subStep]
    exact .conjIntro ok (.conjIntro lt (.conjIntro ((prev.impElim ok).impElim (withinPrev lt)) side))
  have out := (rule scan).runAt ρ v₀
  simp only [subTarget,Term.subst_unary] at out
  exact .impIntro (.impIntro (.impIntro ((mapOne (course Base.proofStep) (runNext scan)).eqTrans out)))

def success (r : feed scan Δ g d b c) (i : Term n)
    (h : Proof Δ (Assembly.checked s (.unary .succ d) g (target scan u d b c t .zero))) :
    Proof Δ (law scan (machine scan s g u d b c t p r.code) Term.var i g u d b c t p) := by
  let R := machine scan s g u d b c t p r.code
  let v := fun j : Fin n => Term.var j.succ
  let A := law scan R v (.var 0) (rise g) (rise u) (rise d) (rise b) (rise c) (rise t) (rise p)
  have y : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.conj
      (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))))) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero]
      exact beginAt scan h
    · simp only [A,atSuccessor,subLaw,stepRise,Term.subst,Fin.cases_zero]
      exact moveAt scan r
  have z := Proof.allElim i y
  simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero] at z
  exact z

def finish (r : feed scan Δ g d b c) (h : Proof Δ (start g u d b c t p))
    (base : Row Δ (.unary .succ d) g (target scan u d b c t .zero)) :
    Row Δ (.unary .succ d) g (target scan u d b c t d) :=
  ⟨_,((success scan r d base.check).impElim h).impElim (withinSelf d)⟩

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
