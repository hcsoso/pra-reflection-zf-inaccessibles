import TimeTravelZF.ScheduleFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

variable {k : Nat} {x y r : Term n}

/-- A successful branch certifies both that the comparison passed and
that its continuation returned one. -/
def acceptZero (h : Proof Δ (.eq (.ternary .ifZero x r .zero) .one)) :
    Proof Δ (.conj (.eq x .zero) (.eq r .one)) := by
  have z : Proof Δ (.eq x .zero) := by
    refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
    let Γ := (Formula.eq x .zero).neg :: Δ
    have positive : Proof Γ (.eq x (.unary .succ (.unary .pred x))) :=
      .impElim (zeroCases _) (.logical (.premise .zero))
    have no := (mapThree .ifZero positive (.refl r) (.refl .zero)).eqTrans (succBranch _ _ _)
    exact .absurd (.impElim (.succNotZero .zero) ((PRA.under _ h.symmEq).eqTrans no))
  exact .conjIntro z (((mapThree .ifZero z (.refl r) (.refl .zero)).eqTrans
    (zeroBranch _ _)).symmEq.eqTrans h)

def bothSubZero (h : Proof Δ (.eq (.binary .sub x y) .zero))
    (g : Proof Δ (.eq (.binary .sub y x) .zero)) : Proof Δ (.eq x y) := by
  refine casesOf (P := lower x y) (Q := upper x y) (Internal.compare x y) ?_ ?_
  · have a : Proof (lower x y :: Δ) (lower x y) := .logical (.premise .zero)
    exact a.symmEq.eqTrans ((mapTwo .add (.refl y) (PRA.under _ h)).eqTrans (addZero _))
  · have a : Proof (upper x y :: Δ) (upper x y) := .logical (.premise .zero)
    have pos := (mapTwo .sub a.symmEq (.refl x)).eqTrans (cancelFirst _ _)
    exact .absurd (.impElim (.succNotZero _) (pos.symmEq.eqTrans (PRA.under _ g)))

def diffSelf (x : Term n) : Proof Δ (.eq (.binary .sub x x) .zero) :=
  (mapTwo .sub (addZero x).symmEq (.refl x)).eqTrans (cancelFirst _ _)

def gate (a b c : Program k) :=
  ifZero.apply₃ (sub.apply₂ a b) (ifZero.apply₃ (sub.apply₂ b a) c (.zero k)) (.zero k)

def gateEquation (a b c : Program k) (xs : Fin k → Term n)
    (ha : Proof Δ (.eq (.app a xs) x)) (hb : Proof Δ (.eq (.app b xs) y)) :
    Proof Δ (.eq (.app (gate a b c) xs)
      (.ternary .ifZero (.binary .sub x y)
        (.ternary .ifZero (.binary .sub y x) (.app c xs) .zero) .zero)) :=
  ternaryComp .ifZero _ _ (.zero k) xs (binaryComp .sub a b xs ha hb)
    (ternaryComp .ifZero _ c (.zero k) xs (binaryComp .sub b a xs hb ha)
      (.refl _) (.equation (.zero xs))) (.equation (.zero xs))

def gateIntro {a b c : Program k} {xs : Fin k → Term n}
    (ha : Proof Δ (.eq (.app a xs) x)) (hb : Proof Δ (.eq (.app b xs) y))
    (e : Proof Δ (.eq x y)) (h : Proof Δ (.eq (.app c xs) .one)) :
    Proof Δ (.eq (.app (gate a b c) xs) .one) := by
  have u := (binaryComp .sub a b xs (ha.eqTrans e) hb).eqTrans (diffSelf _)
  have v := (binaryComp .sub b a xs hb (ha.eqTrans e)).eqTrans (diffSelf _)
  exact takeZero _ _ _ xs u (takeZero _ _ _ xs v h)

def gateElim {a b c : Program k} {xs : Fin k → Term n}
    (ha : Proof Δ (.eq (.app a xs) x)) (hb : Proof Δ (.eq (.app b xs) y))
    (h : Proof Δ (.eq (.app (gate a b c) xs) .one)) :
    Proof Δ (.conj (.eq x y) (.eq (.app c xs) .one)) := by
  have l := acceptZero ((gateEquation a b c xs ha hb).symmEq.eqTrans h)
  have s := acceptZero (Proof.conjRight l)
  exact .conjIntro (bothSubZero (.conjLeft l) (.conjLeft s)) (.conjRight s)

end TimeTravelZF.Aux.Replay.Numeric.Internal
