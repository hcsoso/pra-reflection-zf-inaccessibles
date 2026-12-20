import TimeTravelZF.CertificatePolicyTest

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

open Inputs
variable {q : Program 2} {i : Term n}

def branchCheck (q : Program 2) (i x : Term n) :
    ArithmeticRow Δ (.eq (bad q (.unary .succ i) x)
      (select (.binary q i x) (bad q i x) (.unary .succ i))) := by
  let f : Fin 3 → Term n := Fin.cases i (Fin.cases (bad q i x) (Fin.cases x Fin.elim0))
  have base : ArithmeticRow Δ (.eq (bad q (.unary .succ i) x) (.app (Inputs.step q) f)) :=
    ⟨recStep i x (.zero 1) (Inputs.step q),fun _ _ => trivial⟩
  exact base.eqTrans (selection (.binaryApp q (.project f 0) (.project f 2))
    (.project f 1) (.unaryApp .succ (.project f 0)))

def recover (e : ArithmeticRow Δ (branches x y (.unary .succ i) w))
    (h : ArithmeticRow Δ (.eq w .zero)) :
    ArithmeticRow Δ (.conj (.eq y .zero) (.eq x .one)) := by
  have a : ArithmeticRow Δ (.eq x .one) := by
    refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
    have no := ArithmeticRow.impElim (.under (Formula.eq x .one).neg e.conjRight)
      (.logical (.premise .zero))
    exact .impElim ⟨.succNotZero i,fun _ _ => trivial⟩ (no.symmEq.eqTrans (.under _ h))
  exact .conjIntro ((e.conjLeft.impElim a).symmEq.eqTrans h) a

def tests (gt : 3 < slot.arity) (h : Procedure slot Δ (passes q (.unary .succ i) x)) :
    Procedure slot Δ (.conj (passes q i x) (ok q i x)) :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro
    (recover (x := .binary q i x) (y := bad q i x) (i := i) (w := bad q (.unary .succ i) x)
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
    (choose gt (branchCheck q i x))) h

end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
