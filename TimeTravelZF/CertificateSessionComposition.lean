import TimeTravelZF.CertificateArchiveCases

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
open Program PRLogic PRA
variable {n m : Nat} {Δ : List (Formula n)} {x y z a b c : Term n} {slot : Slot 2}
variable {p q r : Program m} {σ : Fin m → Term n}

def applyTwo (gt : 3 < slot.arity) (f : Program 2)
    (h : Procedure slot Δ (.eq (.app p σ) x)) (j : Procedure slot Δ (.eq (.app q σ) y)) :
    Procedure slot Δ (.eq (.app (f.apply₂ p q) σ) (.binary f x y)) :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro (.binaryApp f
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) h) j

def applyThree (gt : 3 < slot.arity) (f : Program 3)
    (h : Procedure slot Δ (.eq (.app p σ) x)) (j : Procedure slot Δ (.eq (.app q σ) y))
    (l : Procedure slot Δ (.eq (.app r σ) z)) :
    Procedure slot Δ (.eq (.app (f.apply₃ p q r) σ) (.ternary f x y z)) :=
  .impElim (.impElim (.impElim (.small gt (.impIntro (.impIntro (.impIntro (.ternaryApp f
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))))) h) j) l

def mapThree (gt : 3 < slot.arity) (f : Program 3)
    (ha : Procedure slot Δ (.eq x a)) (hb : Procedure slot Δ (.eq y b))
    (hc : Procedure slot Δ (.eq z c)) :
    Procedure slot Δ (.eq (.ternary f x y z) (.ternary f a b c)) := by
  let args : Fin 3 → Term n := Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  have left : ArithmeticRow Δ (.eq (.app (f.apply₃ (.proj 0) (.proj 1) (.proj 2)) args)
      (.ternary f x y z)) :=
    .ternaryApp f (.project args 0) (.project args 1) (.project args 2)
  exact .chainEq gt (.small gt left.symmEq) (.applyThree gt f
    (.chainEq gt (.small gt (.project args 0)) ha)
    (.chainEq gt (.small gt (.project args 1)) hb)
    (.chainEq gt (.small gt (.project args 2)) hc))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
