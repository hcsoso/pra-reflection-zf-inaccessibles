import TimeTravelZF.CertificateParameterCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m j k : Nat} {Δ : List (Formula n)} {w x y : Term n}
open Template Template.Unfold
open Base.Equations (result rows)
open Pattern (Slots extend)
namespace Slot
variable (slot : Slot n)

def expr (σ : Fin m → Term n) : Term m → Term n
  | .var i => σ i
  | @Term.app _ q f v =>
    appCode (.numeral q) (slot.code f) (Pattern.args (fun i => expr σ (v i)))

def tuple (σ : Fin m → Term n) (xs : Fin k → Term m) :=
  Pattern.args (fun i => slot.expr σ (xs i))

def exprOk (h : slot.Good Δ) (σ : Fin m → Term n)
    (ok : ∀ i, Proof Δ (expression w (σ i))) (t : Term m) :
    Proof Δ (expression w (slot.expr σ t)) := by
  match t with
  | .var i => exact ok i
  | .app f v =>
    exact applicationOk (valid h f)
      (Pattern.argsProof (fun i => slot.expr σ (v i)) (fun i => exprOk h σ ok (v i)))

def language : Encoding n where
  E := Slots n
  push := extend
  expr σ := slot.expr (σ 0)

def form (σ : Slots n m) (A : Formula m) := slot.language.form σ A

def scope (h : slot.Good Δ) : Scope slot.language Δ where
  Valid := Standard.Admissible Δ
  extend v := Standard.Admissible.up v
  term v x := slot.exprOk h _ (v.valid 0) x

def mapArgs {d : Nat} (σ : Fin m → Term n) (xs : Fin k → Term m) (gs : Arguments k d) :
    Proof Δ (.eq (mapped (.numeral k) (slot.tuple σ xs) (slot.many gs))
      (slot.tuple σ (argumentTerms xs gs))) := by
  match gs with
  | .nil => exact empty _ _
  | .cons f fs =>
    exact (grow _ _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (mapArgs σ xs fs))

def composeEq {d : Nat} (σ : Fin m → Term n) (xs : Fin k → Term m)
    (p : Program d) (gs : Arguments k d) (safe : ¬ slot.marked k d) :
    Proof Δ (.eq (.binary result (slot.expr σ (.app (.comp p gs) xs)) (.numeral 2))
      (slot.expr σ (.app p (argumentTerms xs gs)))) := by
  let w : Term n := .numeral k
  let f := Fuel.compose (.numeral d) (slot.code p) (slot.many gs)
  let v := slot.tuple σ xs
  have h := Template.Unfold.symbol (Δ := Δ) w f v 2
  have e := MP.right h
  have rest := MP.right e
  have row := (binaryComp rows _ _ _ (MP.right rest)
    (pairAt (Template.Unfold.arity w f v 2) (Template.Unfold.vector w f v 2))).eqTrans (slot.mapArgs σ xs gs)
  have out := applyRead (MP.left e) (MP.left rest) row
  rw [expr,code,ite_eq_right safe]
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left h) out)))

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
