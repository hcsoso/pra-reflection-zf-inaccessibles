import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainLevelsRun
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
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y z a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

def slotP (p : Program 2) := succ.apply₁ (succ.apply₁ p)
def double := combine (slotP leftField) (slotP rightField)
def rows := [double,double,double,slotP field,slotP field,slotP rightField,
  constNat 2 1,constNat 2 1,val field,Bounds.both,
  ifLt (val field) (constNat 2 2) (val field) (pred.apply₁ (val field)),val field]
def code := course (rowStep rows)
def count (x : Term n) := Term.unary code x
def valid (w x : Term n) := Bounds.valid code w x
def slot (x : Term n) := Term.unary .succ (.unary .succ x)
def slotAt {ρ : Fin 2 → Term n} {f : Program 2} (h : Proof Δ (.eq (.app f ρ) x)) :
    Proof Δ (.eq (.app (slotP f) ρ) (slot x)) :=
  unaryComp .succ _ _ (unaryComp .succ _ _ h)
def pair0 (x y : Term n) :
    Proof Δ (.eq (count (split (.numeral 0) x y)) (joinValue (slot x) (slot y))) :=
  branch rows 0 _ (combined (slotAt (fstAt _ _ _ _)) (slotAt (sndAt _ _ _ _)))
def pair1 (x y : Term n) :
    Proof Δ (.eq (count (split (.numeral 1) x y)) (joinValue (slot x) (slot y))) :=
  branch rows 1 _ (combined (slotAt (fstAt _ _ _ _)) (slotAt (sndAt _ _ _ _)))
def pair2 (x y : Term n) :
    Proof Δ (.eq (count (split (.numeral 2) x y)) (joinValue (slot x) (slot y))) :=
  branch rows 2 _ (combined (slotAt (fstAt _ _ _ _)) (slotAt (sndAt _ _ _ _)))
def one3 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 3) x)) (slot x)) :=
  branch rows 3 _ (slotAt (MP.right (root (rowStep rows) _)))
def one4 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 4) x)) (slot x)) :=
  branch rows 4 _ (slotAt (MP.right (root (rowStep rows) _)))
def row (x y : Term n) : Proof Δ (.eq (count (split (.numeral 5) x y)) (slot y)) :=
  branch rows 5 _ (slotAt (sndAt _ _ _ _))
def atom6 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 6) x)) .one) :=
  branch rows 6 x (constantAt 1 _)
def atom7 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 7) x)) .one) :=
  branch rows 7 x (constantAt 1 _)

def num (x : Term n) : Proof Δ (.eq (count (cons (.numeral 11) x)) (count x)) :=
  branch rows 11 _ (oneChild _ _ _)

def bound (ok : Proof Δ (fitsWidth w (slot x))) : Proof Δ (Internal.lower w (.unary .succ x)) :=
  Bounds.variableBound (Bounds.transport (Bounds.varEq _).symmEq ok)

def locate (h : Proof Δ (Internal.lower w (.unary .succ x))) : Proof Δ (fitsWidth w (slot x)) :=
  scopedBy (.succNotZero _) (TreeScan.incBound h)

def neg (x : Term n) : Proof Δ (.eq (count (cons (.numeral 8) x)) (count x)) :=
  branch rows 8 _ (oneChild _ _ _)

def join (x y : Term n) : Proof Δ (.eq (count (split (.numeral 9) x y)) (joinValue (count x) (count y))) :=
  branch rows 9 _ (twoChildren _ _ _ _)

def obj (x : Term n) : Proof Δ (.eq (count (cons (.numeral 10) x)) (boundArity (count x))) := by
  let s := rowStep rows
  let z := cons (.numeral 10) x
  let ρ := atRow s z
  have e := oneChild (Δ := Δ) s (.numeral 10) x
  exact branch rows 10 x (ternaryComp .ifZero _ _ _ ρ
    (binaryComp .sub _ _ ρ (constantAt 2 ρ) e) (unaryComp .pred _ ρ e) e)

def move (e : Proof Δ (.eq x y)) (h : Proof Δ (valid w y)) : Proof Δ (valid w x) :=
  Bounds.transport (mapOne code e.symmEq) h

def widen (e : Proof Δ (.eq w v)) (ok : Proof Δ (valid w x)) : Proof Δ (valid v x) :=
  scopedBy (needLive ok) (replaceBound (mapOne .succ e) (.refl _) (slotBound ok))

def atom (h : Proof Δ (.eq (count x) .one)) (w : Term n) : Proof Δ (valid w x) :=
  Bounds.transport h.symmEq (scopedBy (.succNotZero _) (TreeScan.incBound (withinOf (zeroAdd w))))

def joinValid (l : Proof Δ (valid w x)) (r : Proof Δ (valid w y)) :
    Proof Δ (valid w (split (.numeral 9) x y)) := by
  have h := needLive l
  have k := needLive r
  have e := (Script.Scan.passLive (y := .ternary .ifZero (count y) .zero (TreeScan.larger (count x) (count y))) h).eqTrans
    (Script.Scan.passLive k)
  have live := TreeScan.positiveOf (extendBound (Proof.conjLeft (TreeScan.maxBounds _ (count y))) (TreeScan.atLeastOne h))
  have le := TreeScan.capMax (slotBound l) (slotBound r)
  exact Bounds.transport ((join _ _).eqTrans e).symmEq (scopedBy live le)

def bind (h : Proof Δ (valid (.unary .succ w) x)) : Proof Δ (valid w (cons (.numeral 10) x)) := by
  refine Bounds.transport (obj x).symmEq ?_
  exact casesOf (P := Internal.lower (count x) (.unary .succ .one))
    (Q := upper (count x) (.unary .succ .one)) (Internal.compare _ _)
    (TreeScan.bindHigh (PRA.under _ h) assumeEq) (TreeScan.bindLow (PRA.under _ h) assumeEq)

def child (h : Proof Δ (valid w (cons (.numeral 10) x))) : Proof Δ (valid (.unary .succ w) x) := by
  have e := Bounds.transport (obj x) h
  have pos := TreeScan.bodyLive (needLive e)
  exact scopedBy pos (extendBound (TreeScan.incBound (slotBound e)) (TreeScan.bodyBound pos))


def pairAt (h : Proof Δ (.eq (count z) (joinValue (slot x) (slot y))))
    (l : Proof Δ (Internal.lower w (.unary .succ x))) (r : Proof Δ (Internal.lower w (.unary .succ y))) :
    Proof Δ (valid w z) :=
  Bounds.transport h.symmEq (Arity.joinOk (locate l) (locate r))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
