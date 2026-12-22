import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupThrough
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

def peel (a b d : Term n) :
    Proof [] (.imp (accepts d (joinCode 9 a b)) (accepts d b)) :=
  .impIntro (ObjectWalk.DiagonalRead.write
    (ObjectWalk.Pass.underBoth (ObjectWalk.DiagonalRead.read
      (d := d) (f := joinCode 9 a b) (.logical (.premise .zero)))).conjRight)

def peelAt (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hd : Proof Δ (expression w d))
    (h : Row Δ w g (fits (GroupCode.join a b) d)) :
    Row Δ w g (fits b d) := by
  let v := four a b d a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hd (Fin.cases ha (fun j => Fin.elim0 j))))
  let law := peel (.var (n := 4) 0) (.var 1) (.var 2)
  have e : fits (joint a b) d =
      Pattern.form (direct v) (accepts (.var 2) (joinCode 9 (.var 0) (.var 1))) := by
    change fits (joint (Pattern.expr v (.var 0)) (Pattern.expr v (.var 1))) (Pattern.expr v (.var 2)) = _
    rw [jointEq,fitsEq]
  let r := via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) e).mp (h.cast (moveFits (jointCode a b) (.refl _))))
  exact (congrArg (Row Δ w g) (fitsEq v (.var 1) (.var 2))).mpr r

def extend (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (h : Row Δ w g (has a c)) :
    Row Δ w g (has a (denied b c)) := by
  let v := four a b c a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases ha (fun j => Fin.elim0 j))))
  have law : Proof [] (.imp (present (.var (n := 4) 2) (.var 0))
      (present (deniedCtx (.var 1) (.var 2)) (.var 0))) :=
    .impIntro (presentTail _ (.logical (.premise .zero)))
  have e : has a (denied b c) =
      Pattern.form (direct v) (present (deniedCtx (.var 1) (.var 2)) (.var 0)) := by
    change has (Pattern.expr v (.var 0)) (denied (Pattern.expr v (.var 1)) (Pattern.expr v (.var 2))) = _
    rw [deniedEq,hasEq]
  rw [e]
  exact via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) (hasEq v (.var 0) (.var 2))).mp h)

def target (scan : Bool) (a d b c i : Term n) :=
  if scan then has a (current d b c i)
  else fits (.binary rows (.binary .sub d i) b) (number (.unary .succ d))

def start (g a d b c : Term n) :=
  Formula.conj (envOk (.unary .succ d) g) (.conj (expression (.unary .succ d) a)
    (Sequence.prepared d b c))

variable (scan : Bool) {s : Term n}
def step (i s g a d b c : Term n) :=
  Formula.conj (start g a d b c) (.conj (Internal.lower d (.unary .succ i))
    (Assembly.checked s (.unary .succ d) g (target scan a d b c i)))

def wind (h : Proof Δ (step scan i s g a d b c)) :
    Row Δ (.unary .succ d) g (target scan a d b c (.unary .succ i)) := by
  let env := h.conjLeft.conjLeft
  let ok := h.conjLeft.conjRight
  let ready := ok.conjRight
  let lt := h.conjRight.conjLeft
  have z := ((Groups.pass _ _ _ i).impElim ready).impElim (withinPrev lt)
  let prev : Row Δ (.unary .succ d) g (target scan a d b c i) := ⟨s,h.conjRight.conjRight⟩
  cases scan
  · let j := Term.binary .sub d (.unary .succ i)
    have low := TreeScan.replaceBound (.refl _) (posDiff lt)
      (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
    have arg := Groups.argOk (incBound low)
    have tail := ((Groups.prove _ j _).impElim ready.conjLeft).impElim (incBound (withinPrev low))
    let fit := prev.cast (moveFits ((mapTwo rows (posDiff lt) (.refl b)).eqTrans
      (Groups.stepEq j b)) (.refl _))
    exact peelAt env arg tail (numeralOk _ _) fit
  · let r := extend env ok.conjLeft (Groups.advanceBody ready z lt) z.conjRight.conjRight prev
    exact r.cast (moveHas (.refl _) (advanceCtx _ _ _ _).symmEq)

def stepInput := step scan (.var (n := 8) 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
def rule := wind scan (show Proof [stepInput scan] (stepInput scan) from .logical (.premise .zero))

end Sweep
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
