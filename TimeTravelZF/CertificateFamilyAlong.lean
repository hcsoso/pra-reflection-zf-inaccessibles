import TimeTravelZF.CertificatePayloadInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}

namespace Family


def someValue (A : Family Δ (m+1)) : Family Δ m where
  code σ := existsCode (A.code (extend σ))
  valid v := exOk (A.valid v.up)
  move {r c σ τ} h := (r.binder 4 (by decide) _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (A.move h.push))
  align l r h := mapTwo .nodeCode (.refl _) (A.align l.push r.push (Alignment.beneath l r h))

def plugStable (v : Stable Δ σ) (f : Fin j → Term m) : Stable Δ (Pattern.plug σ f) where
  shift d b e i := Standard.copyExpr .shift _ _ _ (v.shift d b e) (f i)
  subst d b e i t := Standard.copyExpr (.inst t) _ _ _ (fun l => v.subst d b e l t) (f i)

def along (A : Family Δ j) (f : Fin j → Term m) : Family Δ m where
  code σ := A.code (Pattern.plug σ f)
  valid v := A.valid (v.plug f)
  move {r c σ τ} h := A.move (fun d i =>
    Standard.copyExpr r (.numeral (c+d)) (σ d) (τ d) (h d) (f i))
  align l r h := A.align (plugStable l f) (plugStable r f)
    (fun i => Alignment.expr h (f i))

def alongAt (A : Family Δ j) (f : Fin j → Term m) (v : ∀ i, Proof Δ (expression w (xs i))) :
    Proof Δ (.eq ((A.along f).atArgs xs)
      (A.atArgs (fun i => Pattern.expr xs (f i)))) :=
  let p := (directValid v).plug f
  A.align p.stable (directValid (p.valid 0)).stable (fun _ => .refl _)

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle