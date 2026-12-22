import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupCore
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

def current (d b c j : Term n) := TupleCode.ctx (state d b c j)
def position (d b c j : Term n) := has (minus (.binary rows (.binary .sub d j) b)) (current d b c j)

def negative (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hc : Proof Δ (expression w c)) : Row Δ w g (has (minus a) (denied a c)) := by
  let v := Scan.slots a c
  have ok : ∀ j, Proof Δ (expression w (v j)) := Fin.cases ha (Fin.cases hc (fun i => Fin.elim0 i))
  have e : has (minus a) (denied a c) =
      Pattern.form (direct v) (present (deniedCtx (.var 0) (.var 1)) (tagTerm 8 (.var 0))) := by
    change has (minus (Pattern.expr v (.var 0))) (denied (Pattern.expr v (.var 0))
      (Pattern.expr v (.var 1))) = _
    rw [minusEq,deniedEq,hasEq]
  rw [e]
  exact Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) (presentHead _ _)

def advanceCtx (d b c j : Term n) :
    let z := state d b c j
    Proof Δ (.eq (current d b c (.unary .succ j)) (denied (GroupCode.row z) (TupleCode.ctx z))) :=
  Sequence.headEq (Sequence.restEq (Sequence.restEq (Groups.desc _ _ _ _)))

def nextPosition (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c)) (lt : Proof Δ (Internal.lower d (.unary .succ j))) :
    Row Δ (.unary .succ d) g (position d b c (.unary .succ j)) := by
  let h := ((Groups.pass d b c j).impElim ready).impElim (withinPrev lt)
  let y := negative env (Groups.advanceBody ready h lt) h.conjRight.conjRight
  let e := mapTwo rows ((mapOne .pred h.conjLeft).eqTrans (subSucc d j).symmEq) h.conjRight.conjLeft
  exact y.cast (moveHas (moveMinus e) (advanceCtx _ _ _ _).symmEq)

def moveCurrent (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (current d b c i) (current d b c j)) :=
  mapOne tailP (mapOne headP (mapOne headP (mapTwo (run down) e (.refl _))))

def movePosition (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (position d b c i) (position d b c j)) :=
  moveHas (moveMinus (mapTwo rows (mapTwo .sub (.refl d) e) (.refl b))) (moveCurrent e)

def positionAt (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c))
    (base : Row Δ (.unary .succ d) g (position d b c .zero))
    (lt : Proof Δ (Internal.lower d j)) : Row Δ (.unary .succ d) g (position d b c j) := by
  let H := Formula.eq j (.unary .succ (.unary .pred j))
  have pos : Proof (H :: Δ) H := assumeEq
  let r := nextPosition (PRA.under H env) (PRA.under H ready)
    (TreeScan.replaceBound (.refl _) pos (PRA.under H lt))
  let l : Row (.eq j .zero :: Δ) (.unary .succ d) g (position d b c .zero) :=
    ⟨_,PRA.under _ base.check⟩
  let a := l.cast (movePosition (j := j) (Proof.symmEq assumeEq))
  let z := r.cast (movePosition pos.symmEq)
  refine ⟨.ternary .ifZero j a.code z.code, casesOf (zeroCases j) ?_ ?_⟩
  · exact (mapOne (course Base.proofStep)
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _))).eqTrans a.check
  · exact (mapOne (course Base.proofStep)
      ((mapThree .ifZero pos (.refl _) (.refl _)).eqTrans (succBranch _ _ _))).eqTrans z.check

def reverseEq (h : Proof Δ (returning d b c t i))
    (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    let z := state d b c (.binary .sub d (.unary .succ i))
    Proof Δ (.eq (first (backAt d b c t (.unary .succ i)))
      (joined (GroupCode.input z) (GroupCode.row z) (TupleCode.ctx z)
        (first (backAt d b c t i)))) := by
  intro z
  let j := Term.binary .sub d (.unary .succ i)
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run down) (posDiff lt) (.refl _))))).eqTrans (Groups.stackNext d b c j))
  have step := (Sequence.next (Δ := Δ) GroupCode.back i (cons t (stack (state d b c d)))).eqTrans
    (Groups.backEq _)
  have v := Sequence.headEq a
  exact (Sequence.headEq step).eqTrans (exprMove (equalFour (Sequence.headEq v)
    (Sequence.headEq (Sequence.restEq v)) (Sequence.restEq (Sequence.restEq v)) (.refl _))
      (Assemble.withTail (.var 0) (.var 1) (.var 2) (.var 3)))


def turn (lt : Proof Δ (Internal.lower d i)) :
    Proof Δ (.eq (.binary .sub d (.binary .sub d i)) i) :=
  (mapTwo .sub lt.symmEq (.refl _)).eqTrans (cancelAdd _ _)

def slot (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c)) (lt : Proof Δ (Internal.lower d (.unary .succ i)))
    (base : Row Δ (.unary .succ d) g (position d b c .zero)) :
    let z := state d b c (.binary .sub d (.unary .succ i))
    Row Δ (.unary .succ d) g (has (minus (GroupCode.join (GroupCode.input z) (GroupCode.row z)))
      (TupleCode.ctx z)) := by
  intro z
  let j := Term.binary .sub d (.unary .succ i)
  have low := TreeScan.replaceBound (.refl _) (posDiff lt)
    (withinOf ((addComm _ _).eqTrans (withinPrev lt)))
  let h := ((Groups.pass d b c j).impElim ready).impElim (withinPrev low)
  let r := positionAt env ready base (withinPrev low)
  have e := (mapTwo rows h.conjLeft.symmEq h.conjRight.conjLeft.symmEq)
  have f := h.conjLeft.eqTrans (turn lt)
  have l := (mapOne .pred f).eqTrans (predSucc i)
  have y := (mapTwo rows f (.refl (first (rest z)))).eqTrans (Groups.stepEq i _)
  exact r.cast (moveHas (moveMinus (e.eqTrans (y.eqTrans
    (mapTwo GroupCode.joinP (mapOne GroupCode.argP l.symmEq) (mapTwo rows l.symmEq (.refl _)))))) (.refl _))

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
