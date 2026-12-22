import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineSpot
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
namespace Carry
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open TupleCode (first rest blocks run down stack)
open Sequence (state before backAt returning)
variable {u : Term n}

def target (scan : Bool) (u d b c t i : Term n) :=
  let y := first (backAt d b c t i)
  let l := Term.binary .sub d i
  if scan then read u y (current d b c l) else wide y (number (.unary .succ l))

def start (g u d b c t p : Term n) :=
  Formula.conj (envOk (.unary .succ d) g) (.conj (symbolOk (.numeral 3) u)
    (.conj (Sequence.prepared d b c) (.conj (expression (.unary .succ d) t)
      (Assembly.checked p (.unary .succ d) g (position d b c .zero)))))

variable (scan : Bool) {s : Term n}

def step (i s g u d b c t p : Term n) :=
  Formula.conj (start g u d b c t p) (.conj (Internal.lower d (.unary .succ i))
    (Assembly.checked s (.unary .succ d) g (target scan u d b c t i)))

def wind (h : Proof Δ (step scan i s g u d b c t p)) :
    Row Δ (.unary .succ d) g (target scan u d b c t (.unary .succ i)) := by
  let env := h.conjLeft.conjLeft
  let ok := h.conjLeft.conjRight
  let ready := ok.conjRight.conjLeft
  let lt := h.conjRight.conjLeft
  let base : Row Δ (.unary .succ d) g (position d b c .zero) :=
    ⟨p,ok.conjRight.conjRight.conjRight⟩
  have ret := (((Sequence.reversePass d b c t i).impElim ready).impElim
    ok.conjRight.conjRight.conjLeft).impElim (withinPrev lt)
  let j := Term.binary .sub d (.unary .succ i)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt)
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  have z := ((Sequence.pass _ _ _ j).impElim ready).impElim (withinPrev low)
  have hi := Sequence.advanceInput z low
  have hb := Sequence.advanceBody ready z low
  have hc := z.conjRight.conjRight
  have e := reverseEq ret lt
  let prev : Row Δ (.unary .succ d) g (target scan u d b c t i) := ⟨s,h.conjRight.conjRight⟩
  cases scan
  · let r := prev.cast (moveWide (.refl _) (mapOne Target.numerals (mapOne .succ (posDiff lt))))
    exact (bindWidth env hi hb hc ret.conjRight r).cast (moveWide e.symmEq (.refl _))
  · let r := prev.cast (moveRead (.refl _) ((moveCurrent (posDiff lt)).eqTrans (advanceCtx d b c j)))
    let slot := getBinder z low (positionAt env ready base (withinPrev low))
    exact (bind env ok.conjLeft hi hb hc ret.conjRight slot r).cast (moveRead e.symmEq (.refl _))

def stepInput := step scan (.var (n := 10) 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)
  (.var 7) (.var 8) (.var 9)

def rule := wind scan (show Proof [stepInput scan] (stepInput scan) from .logical (.premise .zero))

theorem subTarget (σ : Fin n → Term m) :
    (target scan u d b c t i).subst σ = target scan (u.subst σ) (d.subst σ) (b.subst σ)
      (c.subst σ) (t.subst σ) (i.subst σ) := by
  cases scan <;> simp only [target,Bool.false_eq_true,ite_false,ite_true,subRead,subWide,number,
    current,TupleCode.ctx,backAt,stack,state,Sequence.push,cons,TupleCode.first,rest,Term.subst_unary,
    Term.subst_binary,Term.subst_zero]

theorem subStart (σ : Fin n → Term m) :
    (start g u d b c t p).subst σ = start (g.subst σ) (u.subst σ) (d.subst σ)
      (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  simp only [start,envOk,symbolOk,Sequence.prepared,expression,Assembly.checked,seq,position,
    remaining,subMember,current,TupleCode.ctx,state,Sequence.push,cons,TupleCode.first,rest,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst]

theorem subStep (σ : Fin n → Term m) :
    (step scan i s g u d b c t p).subst σ = step scan (i.subst σ) (s.subst σ) (g.subst σ)
      (u.subst σ) (d.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) := by
  simp only [step,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,Formula.subst,
    Term.subst_binary,Term.subst_unary]

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
