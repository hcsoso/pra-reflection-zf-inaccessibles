import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupSlot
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

def target (scan : Bool) (u d b c t i : Term n) :=
  let y := first (backAt d b c t i)
  let l := Term.binary .sub d i
  if scan then Carry.read u y (current d b c l) else wide y (number (.unary .succ d))

def start (g u d b c t p : Term n) :=
  Formula.conj (envOk (.unary .succ d) g) (.conj (symbolOk (.numeral 3) u)
    (.conj (Sequence.prepared d b c) (.conj (expression (.unary .succ d) t)
      (Assembly.checked p (.unary .succ d) g (position d b c .zero)))))

variable (scan : Bool) {s : Term n}

def supply (d b c i : Term n) :=
  if scan then has (.unary GroupCode.argP i) (current d b c (.binary .sub d (.unary .succ i)))
  else fits (.binary rows i b) (number (.unary .succ d))

def step (i s g u d b c t p q : Term n) :=
  Formula.conj (start g u d b c t p) (.conj (Internal.lower d (.unary .succ i))
    (.conj (Assembly.checked s (.unary .succ d) g (target scan u d b c t i))
      (Assembly.checked q (.unary .succ d) g (supply scan d b c i))))

def wind (h : Proof Δ (step scan i s g u d b c t p q)) :
    Row Δ (.unary .succ d) g (target scan u d b c t (.unary .succ i)) := by
  let env := h.conjLeft.conjLeft
  let ok := h.conjLeft.conjRight
  let ready := ok.conjRight.conjLeft
  let lt := h.conjRight.conjLeft
  let base : Row Δ (.unary .succ d) g (position d b c .zero) :=
    ⟨p,ok.conjRight.conjRight.conjRight⟩
  have ret := (((Groups.reversePass d b c t i).impElim ready).impElim
    ok.conjRight.conjRight.conjLeft).impElim (withinPrev lt)
  let j := Term.binary .sub d (.unary .succ i)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt)
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  have z := ((Groups.pass _ _ _ j).impElim ready).impElim (withinPrev low)
  have hi := Groups.advanceInput z low
  have hb := Groups.advanceBody ready z low
  have hc := z.conjRight.conjRight
  have e := reverseEq ret lt
  let prev : Row Δ (.unary .succ d) g (target scan u d b c t i) := ⟨s,h.conjRight.conjRight.conjLeft⟩
  let feed : Row Δ (.unary .succ d) g (supply scan d b c i) := ⟨q,h.conjRight.conjRight.conjRight⟩
  have l := (mapOne .pred (z.conjLeft.eqTrans (turn lt))).eqTrans (predSucc i)
  cases scan
  · let fit := feed.cast (moveFits (mapTwo rows l.symmEq z.conjRight.conjLeft.symmEq) (.refl _))
    let r := joinedWide env hi hb hc ret.conjRight (numeralOk _ _) fit prev
    exact r.cast (moveWide e.symmEq (.refl _))
  · let r := prev.cast (moveRead (.refl _) ((moveCurrent (posDiff lt)).eqTrans (advanceCtx d b c j)))
    let yes := feed.cast (moveHas (mapOne GroupCode.argP l.symmEq) (.refl _))
    let no := slot env ready lt base
    exact (pass env ok.conjLeft hi hb hc ret.conjRight yes no r).cast (moveRead e.symmEq (.refl _))

def stepInput := step scan (.var (n := 11) 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)
  (.var 7) (.var 8) (.var 9) (.var 10)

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
    subMinus,subHas,current,TupleCode.ctx,state,Sequence.push,cons,TupleCode.first,rest,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst]

theorem subSupply (σ : Fin n → Term m) :
    (supply scan d b c i).subst σ = supply scan (d.subst σ) (b.subst σ) (c.subst σ) (i.subst σ) := by
  cases scan <;> simp only [supply,Bool.false_eq_true,ite_false,ite_true,subHas,subFits,number,
    current,TupleCode.ctx,state,Sequence.push,cons,TupleCode.first,rest,Term.subst_unary,
    Term.subst_binary,Term.subst_zero]

theorem subStep (σ : Fin n → Term m) :
    (step scan i s g u d b c t p q).subst σ = step scan (i.subst σ) (s.subst σ) (g.subst σ)
      (u.subst σ) (d.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) (p.subst σ) (q.subst σ) := by
  simp only [step,subSupply,subStart,Internal.lower,Assembly.checked,seq,cons,subTarget,Formula.subst,
    Term.subst_binary,Term.subst_unary]

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
