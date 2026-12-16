import TimeTravelZF.BookWalkReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
namespace Walk
variable {f u v z : Term n} {ys : Fin 3 → Term n} {P Q : Program 3}
open Library.Eval
variable {Γ : Ctx}
def mismatch {i : Nat} (ne : i ≠ 6)
    (e : Proof Δ (.eq (tagTerm i a) (tagTerm 6 b))) : Proof Δ R :=
  .absurd (.impElim (Travel.Anchor.distinct i 6 ne)
    ((headEq _ _).symmEq.eqTrans ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _))))

def transportEq {A : F} (facts : Equations Δ Γ (frame w)) (pos : A ∈ Γ)
    (t s : Num) (link : Proof Δ (.eq (label w 0 A) (label g 0 (.numEq t s)))) :
    Proof Δ (.eq (interpret (frame g) t) (interpret (frame g) s)) := by
  cases A with
  | eq => exact mismatch (i := 0) (by decide) link
  | mem => exact mismatch (i := 1) (by decide) link
  | prec => exact mismatch (i := 2) (by decide) link
  | roof => exact mismatch (i := 3) (by decide) link
  | bank => exact mismatch (i := 4) (by decide) link
  | row => exact mismatch (i := 5) (by decide) link
  | lt => exact mismatch (i := 7) (by decide) link
  | neg => exact mismatch (i := 8) (by decide) link
  | conj => exact mismatch (i := 9) (by decide) link
  | ex => exact mismatch (i := 10) (by decide) link
  | exN => exact mismatch (i := 11) (by decide) link
  | numEq p q =>
    have fields := strip 6 link
    have l := (pairFields.left _ _).symmEq.eqTrans
      ((mapOne .leftCode fields).eqTrans (pairFields.left _ _))
    have r := (pairFields.right _ _).symmEq.eqTrans
      ((mapOne .rightCode fields).eqTrans (pairFields.right _ _))
    have mid := (frameEq w p).eqTrans ((facts p q pos).eqTrans (frameEq w q).symmEq)
    exact (frameEq g t).symmEq.eqTrans ((agreeValue l).symmEq.eqTrans
      (mid.eqTrans ((agreeValue r).eqTrans (frameEq g s))))

def transport {A B : F} (facts : Equations Δ Γ (frame w)) (pos : A ∈ Γ)
    (link : Proof Δ (.eq (code w (val (form A))) (code g (val (form B))))) :
    Equations Δ [B] (frame g) := by
  intro p q mem
  have eq := List.mem_singleton.mp mem
  subst B
  exact transportEq facts pos p q ((codeEq w A).symmEq.eqTrans (link.eqTrans (codeEq g _)))
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
