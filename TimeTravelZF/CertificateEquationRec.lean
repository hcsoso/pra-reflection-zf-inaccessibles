import TimeTravelZF.CertificateEquationMap

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Unfold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Base.Equations (given result applyP)
open Coding (node)
variable {n m k : Nat} {Δ : List (Formula n)} {x y z a b w f v : Term n}
variable {i j l : Nat} {p q u : Program 2}

open Pattern (expr)

def recZero (σ : Fin m → Term n) (xs : Fin k → Term m)
    (p : Program k) (s : Program (k+2)) :
    Proof Δ (.eq (.binary result (expr σ (.app (.recNat p s) (Fin.cases .zero xs))) (.numeral 3))
      (expr σ (.app p xs))) := by
  let w : Term n := .numeral (k+1)
  let f : Term n := .numeral (program (.recNat p s))
  let v := cons (expr σ .zero) (tuple σ xs)
  let b := node (program p) (program s)
  have info := (payload (Δ := Δ) 4 b w v 3).eqTrans (nodeNumeral (program p) (program s))
  have first := (MP.left (vector (Δ := Δ) w f v 3)).eqTrans (Standard.zero (fun _ => σ))
  have m₀ := (unaryComp .pred _ _ (arity (Δ := Δ) w f v 3)).eqTrans (predSucc (.numeral k))
  have body := applyRead m₀ (MP.left info) (MP.right (vector w f v 3))
  have out := matched first (constantAt Base.Equations.literal _) body
  exact finish (j := 3) (skip (by decide : 0 < 3) (skip (by decide : 1 < 3)
    (skip (by decide : 2 < 3) (hit (tag 4 b w v 3) out))))

def succAt {ρ : Fin 2 → Term n} (h : Proof Δ (.eq (.app p ρ) x)) :
    Proof Δ (.eq (.app (Base.successor p) ρ) (successorCode x)) :=
  applyRead (constantAt 1 ρ) (constantAt (program .succ) ρ) (pairAt h (.equation (.zero ρ)))

def recSucc (σ : Fin m → Term n) (xs : Fin k → Term m) (t : Term m)
    (p : Program k) (s : Program (k+2)) :
    Proof Δ (.eq (.binary result (expr σ
      (.app (.recNat p s) (Fin.cases (.unary .succ t) xs))) (.numeral 4))
      (expr σ (.app s (Fin.cases t (Fin.cases (.app (.recNat p s) (Fin.cases t xs)) xs))))) := by
  let w : Term n := .numeral (k+1)
  let f : Term n := .numeral (program (.recNat p s))
  let v := cons (successorCode (expr σ t)) (tuple σ xs)
  let b := node (program p) (program s)
  have info := (payload (Δ := Δ) 4 b w v 4).eqTrans (nodeNumeral (program p) (program s))
  have first := MP.left (vector (Δ := Δ) w f v 4)
  have rest := MP.right (vector (Δ := Δ) w f v 4)
  have prev := MP.left (MP.right (MP.right (MP.right first)))
  have width := arity (Δ := Δ) w f v 4
  have call := applyRead width (symbol w f v 4) (pairAt prev rest)
  have body := applyRead (unaryComp .succ _ _ width) (MP.right info)
    (pairAt prev (pairAt call rest))
  have out := matched first (succAt prev) body
  exact finish (j := 4) (skip (by decide : 0 < 4) (skip (by decide : 1 < 4)
    (skip (by decide : 2 < 4) (skip (by decide : 3 < 4) (hit (tag 4 b w v 4) out)))))

end TimeTravelZF.Arithmetic.Certificate.Template.Unfold
