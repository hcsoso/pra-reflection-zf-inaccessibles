import TimeTravelZF.CertificateArityRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Bounds
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)

def oneChild (s : Program 2) (i x : Term n) :
    Proof Δ (reads s (val field) (cons i x) (.unary (course s) x)) := by
  let z := cons i x
  have h := root (Δ := Δ) s z
  exact (ternaryComp .readTable _ _ _ (atRow s z) h (tableAt s z) (MP.right h)).eqTrans
    (Unary.readBody s _ _)

def fstAt (s : Program 2) (i x y : Term n) :
    Proof Δ (reads s leftField (Translation.split i x y) x) :=
  (unaryComp .leftCode _ _ (MP.right (root _ _))).eqTrans (pairFields.left _ _)
def sndAt (s : Program 2) (i x y : Term n) :
    Proof Δ (reads s rightField (Translation.split i x y) y) :=
  (unaryComp .rightCode _ _ (MP.right (root _ _))).eqTrans (pairFields.right _ _)

def combined {ρ : Fin 2 → Term n} (l : Proof Δ (.eq (.app f ρ) x))
    (r : Proof Δ (.eq (.app k ρ) y)) :
    Proof Δ (.eq (.app (combine f k) ρ) (joinValue x y)) := by
  have z : Proof Δ (.eq (.app (.zero 2) ρ) .zero) := .equation (.zero ρ)
  exact ternaryComp .ifZero _ _ _ ρ l z (ternaryComp .ifZero _ _ _ ρ r z
    (ternaryComp .ifZero _ _ _ ρ (binaryComp .sub _ _ ρ r l) l r))

def twoChildren (s : Program 2) (i x y : Term n) :
    Proof Δ (reads s both (Translation.split i x y)
      (joinValue (.unary (course s) x) (.unary (course s) y))) := by
  let z := Translation.split i x y
  let ρ := atRow s z
  have h := root (Δ := Δ) s z
  have t := tableAt (Δ := Δ) s z
  have l := ternaryComp .readTable _ _ _ ρ h t (fstAt s i x y)
  have r := ternaryComp .readTable _ _ _ ρ h t (sndAt s i x y)
  exact combined (l.eqTrans (TreeScan.readBelow s ((lhsLt i x y).symmEq.eqTrans (addComm _ _))))
    (r.eqTrans (TreeScan.readBelow s ((rhsLt i x y).symmEq.eqTrans (addComm _ _))))

def varEq (x : Term n) :
    Proof Δ (.eq (.unary termArity (cons .zero x)) (.unary .succ (.unary .succ x))) := by
  let s := rowStep termRows
  let z := cons .zero x
  exact branch termRows 0 x (unaryComp .succ _ _ (unaryComp .succ _ _ (MP.right (root s z))))

def literalEq (x : Term n) :
    Proof Δ (.eq (.unary termArity (cons .one x)) (.ternary .ifZero x .one .zero)) := by
  let s := rowStep termRows
  let z := cons .one x
  let ρ := atRow s z
  exact branch termRows 1 x (ternaryComp .ifZero field (constNat 2 1) (.zero 2) ρ
    (MP.right (root s z)) (constantAt 1 ρ) (.equation (.zero ρ)))

def nextEq (x : Term n) :
    Proof Δ (.eq (.unary termArity (cons (.numeral 2) x)) (.unary termArity x)) :=
  branch termRows 2 x (oneChild _ _ _)

def plusEq (x y : Term n) :
    Proof Δ (.eq (.unary termArity (Translation.split (.numeral 3) x y))
      (joinValue (.unary termArity x) (.unary termArity y))) :=
  branch termRows 3 _ (twoChildren _ _ _ _)

def timesEq (x y : Term n) :
    Proof Δ (.eq (.unary termArity (Translation.split (.numeral 4) x y))
      (joinValue (.unary termArity x) (.unary termArity y))) :=
  branch termRows 4 _ (twoChildren _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Bounds