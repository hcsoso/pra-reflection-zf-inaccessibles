import TimeTravelZF.CertificatePolicyLogic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}
open ArithmeticRow
variable {w : Term n} {slot : Slot 2}
variable {A B : Formula n}

open Inputs.Test

def reflect (gt : 3 < slot.arity) (f : Fin 2 → Term n) (D : Formula 2) (h : plain D) :
    Procedure slot Δ (relates (D.subst f) (.app (code D) f)) := by
  match D with
  | .falsum =>
    exact .small gt (.conjIntro (.impIntro (.absurd (.logical (.premise .zero))))
      (.impIntro (absurdZero (.numeral f 0) (.logical (.premise .zero)))))
  | .eq a b => exact equal gt (comparison (.evalTerm f a) (.evalTerm f b))
  | .conj a b =>
    exact connect gt (reflect gt f a h.1) (reflect gt f b h.2)
      (choose gt (selection (.refl (.app (code a) f)) (.refl (.app (code b) f))
        (.numeral f 0))) combine
  | .imp a b =>
    exact connect gt (reflect gt f a h.1) (reflect gt f b h.2)
      (choose gt (selection (.refl (.app (code a) f)) (.refl (.app (code b) f))
        (.numeral f 1))) imply
  | .all _ | .ex _ => exact False.elim h

def read (gt : 3 < slot.arity) (f : Fin 2 → Term n) {D : Formula 2} (free : QuantifierFree D)
    (h : Procedure slot Δ (.eq (.app (code D) f) .one)) :
    Procedure slot Δ (D.subst f) :=
  .impElim (.conjRight (reflect gt f D (plainOf free))) h

end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
