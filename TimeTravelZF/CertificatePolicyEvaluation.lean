import TimeTravelZF.CertificatePolicyJoint

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ArithmeticRow
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}

def consEq {f g : Fin m → Term n} (p : ArithmeticRow Δ (.eq x y))
    (q : ∀ i, ArithmeticRow Δ (.eq (f i) (g i))) (i : Fin (m+1)) :
    ArithmeticRow Δ (.eq (Fin.cases x f i) (Fin.cases y g i)) :=
  Fin.cases p q i

def arguments {j : Nat} {q : Program j} {ys : Fin j → Term n}
    (ne : m ≠ 3) (f : Fin m → Term n) (fs : Arguments m j)
    (h : ∀ i, ArithmeticRow Δ (.eq (argumentTerms f fs i) (ys i))) :
    ArithmeticRow Δ (.eq (.app (.comp q fs) f) (.app q ys)) := by
  refine ⟨Proof.replaceArgs (xs := argumentTerms f fs) (.equation (.comp _ fs f))
    (fun i => (h i).raw), ?_⟩
  intro d lt
  apply Slot.Replacement.safeReplace
  · exact fun e => ne e.1
  · exact fun i => (h i).valid d lt

def evaluate (ne : m ≠ 3) (σ : Fin m → Term n) (t : Term m) :
    ArithmeticRow Δ (.eq (.app (Inputs.Test.term t) σ) (t.subst σ)) := by
  match t with
  | .var i => exact project σ i
  | .app f args =>
    let ps := fun i => Inputs.Test.term (args i)
    refine arguments (ys := fun i => (args i).subst σ) ne σ (Inputs.Test.pack ps) ?_
    intro i
    rw [Inputs.Test.unpack]
    exact evaluate ne σ (args i)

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

def testLaw (ne : m ≠ 3) (gt : 3 < slot.arity) (f : Fin m → Term n) (D : Formula m) (h : plain D) :
    Procedure slot Δ (relates (D.subst f) (.app (code D) f)) := by
  match D with
  | .falsum =>
    exact .small gt (.conjIntro (.impIntro (.absurd (.logical (.premise .zero))))
      (.impIntro (absurdZero (.numeral f 0) (.logical (.premise .zero)))))
  | .eq a b => exact equal gt (comparison (.evaluate ne f a) (.evaluate ne f b))
  | .conj a b =>
    exact connect gt (testLaw ne gt f a h.1) (testLaw ne gt f b h.2)
      (choose gt (selection (.refl (.app (code a) f)) (.refl (.app (code b) f))
        (.numeral f 0))) combine
  | .imp a b =>
    exact connect gt (testLaw ne gt f a h.1) (testLaw ne gt f b h.2)
      (choose gt (selection (.refl (.app (code a) f)) (.refl (.app (code b) f))
        (.numeral f 1))) imply
  | .all _ | .ex _ => exact False.elim h


end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
