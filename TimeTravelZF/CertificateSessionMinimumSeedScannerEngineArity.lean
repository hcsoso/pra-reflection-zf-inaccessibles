import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthMatrix
import TimeTravelZF.CertificateInstanceRaise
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

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)
def pairBranch := combine (termArity.apply₁ leftField) (termArity.apply₁ rightField)
def rows := [constNat 2 1,constNat 2 1,constNat 2 1,constNat 2 1,constNat 2 1,
  termArity.apply₁ leftField,pairBranch,pairBranch,val field,Bounds.both,val field,
  ifLt (val field) (constNat 2 2) (val field) (pred.apply₁ (val field))]
def code := course (rowStep rows)
def count (x : Term n) := Term.unary code x
def valid (w x : Term n) := Bounds.valid code w x

def atom0 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 0) x)) .one) :=
  branch rows 0 x (constantAt 1 _)

def atom1 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 1) x)) .one) :=
  branch rows 1 x (constantAt 1 _)

def atom2 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 2) x)) .one) :=
  branch rows 2 x (constantAt 1 _)

def atom3 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 3) x)) .one) :=
  branch rows 3 x (constantAt 1 _)

def atom4 (x : Term n) : Proof Δ (.eq (count (cons (.numeral 4) x)) .one) :=
  branch rows 4 x (constantAt 1 _)

def row (x y : Term n) :
    Proof Δ (.eq (count (split (.numeral 5) x y)) (.unary termArity x)) :=
  branch rows 5 _ (unaryComp termArity _ _ (fstAt _ _ _ _))

def pair6 (x y : Term n) :
    Proof Δ (.eq (count (split (.numeral 6) x y)) (joinValue (.unary termArity x) (.unary termArity y))) :=
  branch rows 6 _ (combined (unaryComp termArity _ _ (fstAt _ _ _ _))
    (unaryComp termArity _ _ (sndAt _ _ _ _)))

def pair7 (x y : Term n) :
    Proof Δ (.eq (count (split (.numeral 7) x y)) (joinValue (.unary termArity x) (.unary termArity y))) :=
  branch rows 7 _ (combined (unaryComp termArity _ _ (fstAt _ _ _ _))
    (unaryComp termArity _ _ (sndAt _ _ _ _)))

def neg (x : Term n) : Proof Δ (.eq (count (cons (.numeral 8) x)) (count x)) :=
  branch rows 8 _ (oneChild _ _ _)

def join (x y : Term n) : Proof Δ (.eq (count (split (.numeral 9) x y)) (joinValue (count x) (count y))) :=
  branch rows 9 _ (twoChildren _ _ _ _)

def obj (x : Term n) : Proof Δ (.eq (count (cons (.numeral 10) x)) (count x)) :=
  branch rows 10 _ (oneChild _ _ _)

def num (x : Term n) : Proof Δ (.eq (count (cons (.numeral 11) x)) (boundArity (count x))) := by
  let s := rowStep rows
  let z := cons (.numeral 11) x
  let ρ := atRow s z
  have e := oneChild (Δ := Δ) s (.numeral 11) x
  exact branch rows 11 x (ternaryComp .ifZero _ _ _ ρ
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

def bind (h : Proof Δ (valid (.unary .succ w) x)) : Proof Δ (valid w (cons (.numeral 11) x)) := by
  refine Bounds.transport (num x).symmEq ?_
  exact casesOf (P := Internal.lower (count x) (.unary .succ .one))
    (Q := upper (count x) (.unary .succ .one)) (Internal.compare _ _)
    (TreeScan.bindHigh (PRA.under _ h) assumeEq) (TreeScan.bindLow (PRA.under _ h) assumeEq)

def child (h : Proof Δ (valid w (cons (.numeral 11) x))) : Proof Δ (valid (.unary .succ w) x) := by
  have e := Bounds.transport (num x) h
  have pos := TreeScan.bodyLive (needLive e)
  exact scopedBy pos (extendBound (TreeScan.incBound (slotBound e)) (TreeScan.bodyBound pos))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
