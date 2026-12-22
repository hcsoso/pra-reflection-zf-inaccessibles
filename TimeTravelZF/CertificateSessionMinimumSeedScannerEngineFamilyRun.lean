import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineFamily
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

open Quote (Link call)
open TupleCode (first rest)
open Sequence (state)
namespace Inherit
variable {s : Term n}

variable (scan : Family)

theorem subTarget (σ : Fin n → Term m) :
    (target scan u d b c t i).subst σ = target scan (u.subst σ) (d.subst σ) (b.subst σ)
      (c.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [target,subHas,scan.subValue,Carry.current,TupleCode.ctx,state,Sequence.push,cons,
    TupleCode.first,rest,Term.subst_unary,Term.subst_binary,Term.subst_zero]

def permit (w g u p : Term n) := Formula.eq (scan.left w g u p) (scan.right w g u p)
theorem subPermit (σ : Fin n → Term m) :
    (permit scan w g u p).subst σ = permit scan (w.subst σ) (g.subst σ) (u.subst σ) (p.subst σ) :=
  scan.subPermit σ

theorem subStart (σ : Fin n → Term m) :
    (start scan g u d b c t p).subst σ = start scan (g.subst σ) (u.subst σ) (d.subst σ)
      (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  unfold start
  change (Formula.conj _ (.conj _ (.conj _ (.conj _ (permit scan (.unary .succ d) g u p))))).subst σ = _
  simp only [envOk,Sequence.prepared,expression,Internal.lower,subPermit,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_one]
  rfl

theorem subStep (σ : Fin n → Term m) :
    (step scan i s g u d b c t p).subst σ = step scan (i.subst σ) (s.subst σ) (g.subst σ)
      (u.subst σ) (d.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  simp only [step,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,Formula.subst,
    Term.subst_binary,Term.subst_unary]


def params (s g u d b c t p : Term n) : Fin 8 → Term n :=
  Fin.cases s (Fin.cases g (Fin.cases u (Fin.cases d (four b c t p))))

def builder (i s g u d b c t p : Term n) :=
  Term.app (.recNat (.proj (n := 8) 0) (rule scan).programOf)
    (Fin.cases i (params s g u d b c t p))

theorem subBuilder (σ : Fin n → Term m) :
    (builder scan i s g u d b c t p).subst σ =
      builder scan (i.subst σ) (s.subst σ) (g.subst σ) (u.subst σ) (d.subst σ)
        (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  unfold builder
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun a => Fin.elim0 a))))))))) j <;> rfl

def initial (s g u d b c t p : Term n) :=
  Formula.conj (start scan g u d b c t p) (Assembly.checked s (.unary .succ d) g (target scan u d b c t .zero))

def law (i s g u d b c t p : Term n) :=
  Formula.imp (initial scan s g u d b c t p) (.imp (Internal.lower d (.binary .add t i))
    (Assembly.checked (builder scan i s g u d b c t p) (.unary .succ d) g (target scan u d b c t i)))

theorem subLaw (σ : Fin n → Term m) :
    (law scan i s g u d b c t p).subst σ =
      law scan (i.subst σ) (s.subst σ) (g.subst σ) (u.subst σ) (d.subst σ)
        (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  simp only [law,initial,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,subBuilder,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def beginAt (s g u d b c t p : Term n) : Proof Δ (law scan .zero s g u d b c t p) := by
  let σ := params s g u d b c t p
  have eq : Proof Δ (.eq (builder scan .zero s g u d b c t p) s) :=
    Proof.eqTrans (.equation (.recZero (.proj 0) (rule scan).programOf σ)) (.equation (.proj 0 σ))
  have h : Proof (Internal.lower d (.binary .add t .zero) :: initial scan s g u d b c t p :: Δ)
      (initial scan s g u d b c t p) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro ((mapOne (course Base.proofStep)
    (PRA.under _ (PRA.under _ eq))).eqTrans h.conjRight))

def moveAt (h : Proof Δ (law scan i s g u d b c t p)) :
    Proof Δ (law scan (.unary .succ i) s g u d b c t p) := by
  let σ := params s g u d b c t p
  let r := builder scan i s g u d b c t p
  let ρ : Fin 10 → Term n := Fin.cases i (Fin.cases r σ)
  let H := initial scan s g u d b c t p
  let L := Internal.lower d (.binary .add t (.unary .succ i))
  let Γ := L :: H :: Δ
  have ok : Proof Γ H := .logical (.premise (.succ .zero))
  have lt : Proof Γ L := assumeEq
  have prev := ((PRA.under L (PRA.under H h)).impElim ok).impElim (withinPrev (TreeScan.replaceBound (.refl _) (addSucc t i) lt))
  have v : Proof Γ ((stepInput scan).subst ρ) := by
    rw [stepInput,subStep]
    exact .conjIntro ok.conjLeft (.conjIntro lt prev)
  have out := (rule scan).runAt ρ v
  simp only [subTarget,Term.subst_unary] at out
  exact .impIntro (.impIntro ((mapOne (course Base.proofStep)
    (Proof.equation (.recSucc (.proj 0) (rule scan).programOf σ i))).eqTrans out))

def success (i s g u d b c t p : Term n) : Proof Δ (law scan i s g u d b c t p) := by
  let A := law scan (.var 0) (rise s) (rise g) (rise u) (rise d) (rise b) (rise c) (rise t) (rise p)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj
      (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))))) (.eq _ _))
        (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero]
      exact beginAt scan _ _ _ _ _ _ _ _
    · simp only [A,atSuccessor,subLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveAt scan (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def finish (h : Proof Δ (start scan g u d b c t p)) (lt : Proof Δ (Internal.lower d (.binary .add t i)))
    (r : Row Δ (.unary .succ d) g (has (scan.value u .zero) (Carry.current d b c t))) :
    Row Δ (.unary .succ d) g (target scan u d b c t i) := by
  let o : Row Δ (.unary .succ d) g (target scan u d b c t .zero) :=
    r.cast (moveHas (.refl _) (Carry.moveCurrent (addZero t).symmEq))
  exact ⟨_,((success scan i o.code g u d b c t p).impElim (.conjIntro h o.check)).impElim lt⟩

end Inherit
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
