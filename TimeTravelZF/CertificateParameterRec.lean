import TimeTravelZF.CertificateParameterExpr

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

def recZeroEq (σ : Fin m → Term n) (xs : Fin k → Term m)
    (p : Program k) (s : Program (k+2)) (safe : unmarkedBase slot.arity p) :
    Proof Δ (.eq (.binary result (slot.expr σ (.app (.recNat p s) (Fin.cases .zero xs))) (.numeral 3))
      (slot.expr σ (.app p xs))) := by
  let w : Term n := .numeral (k+1)
  let f := recursion (slot.code p) (slot.code s)
  let v := cons (slot.expr σ .zero) (slot.tuple σ xs)
  change Proof Δ (.eq (.binary result (appCode w (slot.code (.recNat p s)) v) (.numeral 3))
    (slot.expr σ (.app p xs)))
  rw [slot.recCode p s safe]
  have h := Template.Unfold.symbol (Δ := Δ) w f v 3
  have info := MP.right h
  have first := (MP.left (Template.Unfold.vector (Δ := Δ) w f v 3)).eqTrans
    (Standard.zero (fun _ => σ))
  have m₀ := (unaryComp .pred _ _ (Template.Unfold.arity (Δ := Δ) w f v 3)).eqTrans (predSucc (.numeral k))
  have body := applyRead m₀ (MP.left info) (MP.right (Template.Unfold.vector w f v 3))
  have out := MP.matched first (constantAt Base.Equations.literal _) body
  exact finish (j := 3) (skip (by decide : 0 < 3) (skip (by decide : 1 < 3)
    (skip (by decide : 2 < 3) (hit (MP.left h) out))))

def recSuccEq (σ : Fin m → Term n) (xs : Fin k → Term m) (t : Term m)
    (p : Program k) (s : Program (k+2)) (safe : unmarkedBase slot.arity p) :
    Proof Δ (.eq (.binary result (slot.expr σ
      (.app (.recNat p s) (Fin.cases (.unary .succ t) xs))) (.numeral 4))
      (slot.expr σ (.app s (Fin.cases t (Fin.cases (.app (.recNat p s) (Fin.cases t xs)) xs))))) := by
  let w : Term n := .numeral (k+1)
  let f := recursion (slot.code p) (slot.code s)
  let v := cons (successorCode (slot.expr σ t)) (slot.tuple σ xs)
  let t₀ := slot.expr σ t
  let args := slot.tuple σ xs
  change Proof Δ (.eq (.binary result (appCode w (slot.code (.recNat p s)) v) (.numeral 4))
    (appCode (.numeral (k+2)) (slot.code s)
      (cons t₀ (cons (appCode w (slot.code (.recNat p s)) (cons t₀ args)) args))))
  rw [slot.recCode p s safe]
  have h := Template.Unfold.symbol (Δ := Δ) w f v 4
  have info := MP.right h
  have first := MP.left (Template.Unfold.vector (Δ := Δ) w f v 4)
  have rest := MP.right (Template.Unfold.vector (Δ := Δ) w f v 4)
  have prev := MP.left (MP.right (MP.right (MP.right first)))
  have width := Template.Unfold.arity (Δ := Δ) w f v 4
  have call := applyRead width h (pairAt prev rest)
  have body := applyRead (unaryComp .succ _ _ width) (MP.right info)
    (pairAt prev (pairAt call rest))
  have out := MP.matched first (succAt prev) body
  exact finish (j := 4) (skip (by decide : 0 < 4) (skip (by decide : 1 < 4)
    (skip (by decide : 2 < 4) (skip (by decide : 3 < 4) (hit (MP.left h) out)))))

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
