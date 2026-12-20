import TimeTravelZF.CertificatePolicyEvaluation

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}

/-- Bound the arities of applications in the input term only.
A program in head position remains opaque, including unary parameters. -/
def narrow : Term m → Prop
  | .var _ => True
  | @Term.app _ j _ xs => j ≤ 3 ∧ ∀ i, narrow (xs i)

def shallowArgs {j : Nat} {q : Program j} {ys : Fin j → Term n}
    (ne : j ≤ 3) (f : Fin m → Term n) (fs : Arguments m j)
    (h : ∀ i, ArithmeticRow Δ (.eq (argumentTerms f fs i) (ys i))) :
    ArithmeticRow Δ (.eq (.app (.comp q fs) f) (.app q ys)) := by
  refine ⟨Proof.replaceArgs (xs := argumentTerms f fs) (.equation (.comp _ fs f))
    (fun i => (h i).raw), ?_⟩
  intro d lt
  apply Slot.Replacement.safeReplace
  · exact fun e => (Nat.ne_of_lt (Nat.lt_of_le_of_lt ne lt)) e.2
  · exact fun i => (h i).valid d lt

def shallowEval (σ : Fin m → Term n) (t : Term m) (ok : narrow t) :
    ArithmeticRow Δ (.eq (.app (Inputs.Test.term t) σ) (t.subst σ)) := by
  match t with
  | .var i => exact project σ i
  | .app f args =>
    let ps := fun i => Inputs.Test.term (args i)
    rw [narrow] at ok
    refine shallowArgs (ys := fun i => (args i).subst σ) ok.1 σ (Inputs.Test.pack ps) ?_
    intro i
    rw [Inputs.Test.unpack]
    exact shallowEval σ (args i) (ok.2 i)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow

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

def shallow : Formula m → Prop
  | .falsum => True
  | .eq a b => narrow a ∧ narrow b
  | .conj a b | .imp a b => shallow a ∧ shallow b
  | .all _ | .ex _ => False

def shallowTest (gt : 3 < slot.arity) (f : Fin m → Term n) (D : Formula m) (h : shallow D) :
    Procedure slot Δ (relates (D.subst f) (.app (code D) f)) := by
  match D with
  | .falsum =>
    exact .small gt (.conjIntro (.impIntro (.absurd (.logical (.premise .zero))))
      (.impIntro (absurdZero (.numeral f 0) (.logical (.premise .zero)))))
  | .eq a b => exact equal gt (comparison (.shallowEval f a h.1) (.shallowEval f b h.2))
  | .conj a b =>
    exact connect gt (shallowTest gt f a h.1) (shallowTest gt f b h.2)
      (choose gt (selection (.refl (.app (code a) f)) (.refl (.app (code b) f))
        (.numeral f 0))) combine
  | .imp a b =>
    exact connect gt (shallowTest gt f a h.1) (shallowTest gt f b h.2)
      (choose gt (selection (.refl (.app (code a) f)) (.refl (.app (code b) f))
        (.numeral f 1))) imply
  | .all _ | .ex _ => exact False.elim h


end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
