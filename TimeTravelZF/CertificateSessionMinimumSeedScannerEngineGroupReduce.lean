import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupSweep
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

namespace Sweep
open ObjectWalk.DiagonalRead (accepts)

variable (scan : Bool) {s : Term n}
theorem subTarget (σ : Fin n → Term m) :
    (target scan a d b c i).subst σ = target scan (a.subst σ) (d.subst σ) (b.subst σ)
      (c.subst σ) (i.subst σ) := by
  cases scan <;> simp only [target,Bool.false_eq_true,ite_false,ite_true,subHas,subFits,number,
    current,TupleCode.ctx,state,Sequence.push,cons,TupleCode.first,rest,Term.subst_unary,
    Term.subst_binary,Term.subst_zero]

theorem subStart (σ : Fin n → Term m) :
    (start g a d b c).subst σ = start (g.subst σ) (a.subst σ) (d.subst σ)
      (b.subst σ) (c.subst σ) := by
  simp only [start,envOk,Sequence.prepared,expression,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_one]

theorem subStep (σ : Fin n → Term m) :
    (step scan i s g a d b c).subst σ = step scan (i.subst σ) (s.subst σ) (g.subst σ)
      (a.subst σ) (d.subst σ) (b.subst σ) (c.subst σ) := by
  simp only [step,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,Formula.subst,
    Term.subst_binary,Term.subst_unary]

def params (s g u d b c : Term n) : Fin 6 → Term n :=
  Fin.cases s (Fin.cases g (Fin.cases u (Fin.cases d (Scan.slots b c))))

def builder (i s g u d b c : Term n) :=
  Term.app (.recNat (.proj (n := 6) 0) (rule scan).programOf)
    (Fin.cases i (params s g u d b c))

theorem subBuilder (σ : Fin n → Term m) :
    (builder scan i s g u d b c).subst σ =
      builder scan (i.subst σ) (s.subst σ) (g.subst σ) (u.subst σ) (d.subst σ)
        (b.subst σ) (c.subst σ) := by
  unfold builder
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun a => Fin.elim0 a))))))) j <;> rfl

def initial (s g u d b c : Term n) :=
  Formula.conj (start g u d b c) (Assembly.checked s (.unary .succ d) g (target scan u d b c .zero))

def law (i s g u d b c : Term n) :=
  Formula.imp (initial scan s g u d b c) (.imp (Internal.lower d i)
    (Assembly.checked (builder scan i s g u d b c) (.unary .succ d) g (target scan u d b c i)))

theorem subLaw (σ : Fin n → Term m) :
    (law scan i s g u d b c).subst σ =
      law scan (i.subst σ) (s.subst σ) (g.subst σ) (u.subst σ) (d.subst σ)
        (b.subst σ) (c.subst σ) := by
  simp only [law,initial,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,subBuilder,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def beginAt (s g u d b c : Term n) : Proof Δ (law scan .zero s g u d b c) := by
  let σ := params s g u d b c
  have eq : Proof Δ (.eq (builder scan .zero s g u d b c) s) :=
    Proof.eqTrans (.equation (.recZero (.proj 0) (rule scan).programOf σ)) (.equation (.proj 0 σ))
  have h : Proof (Internal.lower d .zero :: initial scan s g u d b c :: Δ)
      (initial scan s g u d b c) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro ((mapOne (course Base.proofStep)
    (PRA.under _ (PRA.under _ eq))).eqTrans h.conjRight))

def moveAt (h : Proof Δ (law scan i s g u d b c)) :
    Proof Δ (law scan (.unary .succ i) s g u d b c) := by
  let σ := params s g u d b c
  let r := builder scan i s g u d b c
  let ρ : Fin 8 → Term n := Fin.cases i (Fin.cases r σ)
  let H := initial scan s g u d b c
  let L := Internal.lower d (.unary .succ i)
  let Γ := L :: H :: Δ
  have ok : Proof Γ H := .logical (.premise (.succ .zero))
  have lt : Proof Γ L := assumeEq
  have prev := ((PRA.under L (PRA.under H h)).impElim ok).impElim (withinPrev lt)
  have v : Proof Γ ((stepInput scan).subst ρ) := by
    rw [stepInput,subStep]
    exact .conjIntro ok.conjLeft (.conjIntro lt prev)
  have out := (rule scan).runAt ρ v
  simp only [subTarget,Term.subst_unary] at out
  exact .impIntro (.impIntro ((mapOne (course Base.proofStep)
    (Proof.equation (.recSucc (.proj 0) (rule scan).programOf σ i))).eqTrans out))

def success (i s g u d b c : Term n) : Proof Δ (law scan i s g u d b c) := by
  let A := law scan (.var 0) (rise s) (rise g) (rise u) (rise d) (rise b) (rise c) 
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) (.eq _ _))
        (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero]
      exact beginAt scan _ _ _ _ _ _
    · simp only [A,atSuccessor,subLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveAt scan (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def finish (h : Proof Δ (start g a d b c)) (lt : Proof Δ (Internal.lower d i))
    (r : Row Δ (.unary .succ d) g (target scan a d b c .zero)) :
    Row Δ (.unary .succ d) g (target scan a d b c i) :=
  ⟨_,((success scan i r.code g a d b c).impElim (.conjIntro h r.check)).impElim lt⟩

variable (env : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Sequence.prepared d b c))

include env ready in
def propagate (ha : Proof Δ (expression (.unary .succ d) a)) (lt : Proof Δ (Internal.lower d i))
    (r : Row Δ (.unary .succ d) g (has a c)) :
    Row Δ (.unary .succ d) g (has a (current d b c i)) :=
  finish true (.conjIntro env (.conjIntro ha ready)) lt
    (r.cast (moveHas (.refl a) (atZero d b c).symmEq))

include env ready in
def reduceAt (lt : Proof Δ (Internal.lower d i))
    (r : Row Δ (.unary .succ d) g (fits (.binary rows d b) (number (.unary .succ d)))) :
    Row Δ (.unary .succ d) g (fits (.binary rows i b) (number (.unary .succ d))) := by
  have low := withinOf ((addComm _ _).eqTrans lt)
  let t := finish false (.conjIntro env (.conjIntro ready.conjLeft ready)) low
    (r.cast (moveFits (mapTwo rows (subZero d).symmEq (.refl b)) (.refl _)))
  exact t.cast (moveFits (mapTwo rows (turn lt) (.refl b)) (.refl _))

end Sweep
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
