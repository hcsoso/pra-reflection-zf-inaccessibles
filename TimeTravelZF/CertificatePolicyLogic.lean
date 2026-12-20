import TimeTravelZF.CertificatePolicyChoose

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

def relates (A : Formula n) (x : Term n) :=
  Formula.conj (.imp A (.eq x .one)) (.imp (.eq x .one) A)

def branches (x y z w : Term n) :=
  Formula.conj (.imp (.eq x .one) (.eq w y)) (.imp (Formula.eq x .one).neg (.eq w z))

def split (P : Formula n) (yes : ArithmeticRow (P :: Δ) A)
    (no : ArithmeticRow (P.neg :: Δ) A) : ArithmeticRow Δ A := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  exact .impElim (.under _ (.impIntro no)) (.impIntro
    (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (.under _ (.under _ (.impIntro yes))) (.logical (.premise .zero)))))

def absurdZero (h : ArithmeticRow Δ (.eq w .zero)) (t : ArithmeticRow Δ (.eq w .one)) :
    ArithmeticRow Δ .falsum :=
  .impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ (t.symmEq.eqTrans h)

def combine (h : ArithmeticRow Δ (branches x y .zero w))
    (a : ArithmeticRow Δ (relates A x)) (b : ArithmeticRow Δ (relates B y)) :
    ArithmeticRow Δ (relates (.conj A B) w) := by
  let C := Formula.conj A B
  let T := Formula.eq w .one
  let X := Formula.eq x .one
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · have p : ArithmeticRow (C :: Δ) C := .logical (.premise .zero)
    have e := (.under C a.conjLeft : ArithmeticRow _ _).impElim p.conjLeft
    exact ((ArithmeticRow.under C h.conjLeft).impElim e).eqTrans
      ((ArithmeticRow.under C b.conjLeft).impElim p.conjRight)
  · have t : ArithmeticRow (T :: Δ) T := .logical (.premise .zero)
    have e : ArithmeticRow (T :: Δ) X := by
      refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
      exact absurdZero (.impElim (.under _ (.under T h.conjRight)) (.logical (.premise .zero)))
        (.under _ t)
    exact .conjIntro (.impElim (.under T a.conjRight) e)
      (.impElim (.under T b.conjRight)
        (((ArithmeticRow.under T h.conjLeft).impElim e).symmEq.eqTrans t))

def imply (h : ArithmeticRow Δ (branches x y .one w))
    (a : ArithmeticRow Δ (relates A x)) (b : ArithmeticRow Δ (relates B y)) :
    ArithmeticRow Δ (relates (.imp A B) w) := by
  let C := Formula.imp A B
  let T := Formula.eq w .one
  let X := Formula.eq x .one
  refine .conjIntro (.impIntro ?_) (.impIntro (.impIntro ?_))
  · refine split X ?_ (.impElim (.under _ (.under C h.conjRight)) (.logical (.premise .zero)))
    have e : ArithmeticRow (X :: C :: Δ) X := .logical (.premise .zero)
    have ay := ArithmeticRow.impElim (.under X (.under C a.conjRight)) e
    have byes := ArithmeticRow.impElim (.under X (.under C b.conjLeft))
      (.impElim (.logical (.premise (.succ .zero))) ay)
    exact (ArithmeticRow.impElim (.under X (.under C h.conjLeft)) e).eqTrans byes
  · have e := ArithmeticRow.impElim (.under A (.under T a.conjLeft)) (.logical (.premise .zero))
    have eq := ArithmeticRow.impElim (.under A (.under T h.conjLeft)) e
    exact .impElim (.under A (.under T b.conjRight))
      (eq.symmEq.eqTrans (.logical (.premise (.succ .zero))))

def connect (gt : 3 < slot.arity) (a : Procedure slot Δ (relates A x))
    (b : Procedure slot Δ (relates B y)) (g : Procedure slot Δ (branches x y z w))
    {C : Formula n}
    (join : ∀ {Γ : List (Formula n)}, ArithmeticRow Γ (branches x y z w) →
      ArithmeticRow Γ (relates A x) → ArithmeticRow Γ (relates B y) → ArithmeticRow Γ C) :
    Procedure slot Δ C :=
  .impElim (.impElim (.impElim (.small gt (.impIntro (.impIntro (.impIntro
    (join (.logical (.premise .zero)) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))))))) a) b) g

end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
