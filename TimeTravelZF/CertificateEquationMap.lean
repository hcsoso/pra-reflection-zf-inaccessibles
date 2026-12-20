import TimeTravelZF.CertificateEquationProjection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Unfold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Base.Equations (given result applyP)
open Coding (node)
variable {n m k : Nat} {Δ : List (Formula n)} {x y z a b w f v : Term n}
variable {i j l : Nat} {p q u : Program 2}

open Base.Equations (rowStep rows)
open Pattern (expr)

def mapped (w v gs : Term n) := Term.binary rows gs (cons w v)

def empty (w v : Term n) : Proof Δ (.eq (mapped w v .zero) .zero) := by
  let xs := Scan.inputs .zero (.binary (paramTable rowStep) .zero (cons w v)) (cons w v)
  exact (courseEquation rowStep .zero (cons w v)).eqTrans
    (takeZero (.proj 0) (.zero 3) _ xs (.equation (.proj 0 xs)) (.equation (.zero xs)))

def grow (w v f fs : Term n) :
    Proof Δ (.eq (mapped w v (cons f fs)) (cons (appCode w f v) (mapped w v fs))) := by
  let t := cons f fs
  let g := cons w v
  let xs := Scan.inputs t (.binary (paramTable rowStep) t g) g
  have i : Proof Δ (.eq (.app (.proj 0) xs) t) := .equation (.proj 0 xs)
  have r : Proof Δ (.eq (.app (.proj 2) xs) g) := .equation (.proj 2 xs)
  have prev := (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs))
    (MP.right i)).eqTrans (TreeScan.paramRead rowStep g (rightBound f fs))
  exact (courseEquation rowStep t g).eqTrans
    (takeSucc _ _ _ xs (i.eqTrans (nodeEq f fs))
      (pairAt (applyRead (MP.left r) (MP.left i) (MP.right r)) prev))

def tuple (σ : Fin m → Term n) (xs : Fin k → Term m) :=
  Pattern.args (fun i => expr σ (xs i))

def mapArgs {d : Nat} (σ : Fin m → Term n) (xs : Fin k → Term m) (gs : Arguments k d) :
    Proof Δ (.eq (mapped (.numeral k) (tuple σ xs) (.numeral (args gs)))
      (tuple σ (argumentTerms xs gs))) := by
  match gs with
  | .nil => exact empty _ _
  | .cons f fs =>
    have h := nodeNumeral (Δ := Δ) (program f) (args fs)
    have e := mapTwo rows h (Proof.refl (cons (.numeral k) (tuple σ xs)))
    exact e.eqTrans ((grow _ _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (mapArgs σ xs fs)))

def compose {d : Nat} (σ : Fin m → Term n) (xs : Fin k → Term m)
    (p : Program d) (gs : Arguments k d) :
    Proof Δ (.eq (.binary result (expr σ (.app (.comp p gs) xs)) (.numeral 2))
      (expr σ (.app p (argumentTerms xs gs)))) := by
  let w : Term n := .numeral k
  let f : Term n := .numeral (program (.comp p gs))
  let v := tuple σ xs
  let b := node (program p) (args gs)
  have e := (payload (Δ := Δ) 3 (node d b) w v 2).eqTrans (nodeNumeral d b)
  have rest := (MP.right e).eqTrans (nodeNumeral (program p) (args gs))
  have row := (binaryComp rows _ _ _ (MP.right rest)
    (pairAt (arity w f v 2) (vector w f v 2))).eqTrans (mapArgs σ xs gs)
  have out := applyRead (MP.left e) (MP.left rest) row
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (tag 3 (node d b) w v 2) out)))

end TimeTravelZF.Arithmetic.Certificate.Template.Unfold
