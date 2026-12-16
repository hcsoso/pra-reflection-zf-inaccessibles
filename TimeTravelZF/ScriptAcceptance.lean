import TimeTravelZF.SourceTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script

def firstState (p ctx : Term n) :=
  Term.unary .succ (.binary .nodeCode (.binary .pairCode p (.binary .pairCode .zero ctx)) .zero)

def firstProgram : Program 2 :=
  succ.apply₁ (nodeCode.apply₂ (pairCode.apply₂ (.proj 0)
    (pairCode.apply₂ (.zero 2) (.proj 1))) (.zero 2))

def finalProgram : Program 1 :=
  ifZero.apply₃ (.proj 0) (.zero 1) (ifZero.apply₃ pred (constNat 1 1) (.zero 1))

def firstEquation (p ctx : Term n) :
    Proof Δ (.eq (.binary firstProgram p ctx) (firstState p ctx)) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases ctx Fin.elim0)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  have a := binaryComp .pairCode (.zero 2) (.proj 1) xs z (.equation (.proj 1 xs))
  have b := binaryComp .pairCode (.proj 0) _ xs (.equation (.proj 0 xs)) a
  exact unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs b z)

def finalEquation (v : Term n) : Proof Δ (.eq (.unary finalProgram v)
    (.ternary .ifZero v .zero (.ternary .ifZero (.unary .pred v) .one .zero))) := by
  let xs : Fin 1 → Term n := Fin.cases v Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  exact ternaryComp .ifZero (.proj 0) _ _ xs (.equation (.proj 0 xs)) z
    (ternaryComp .ifZero .pred _ _ xs (.refl _) (unaryComp .succ _ xs z) z)

def skipZero {x y : Term n} (h : Proof Δ (.eq (.ternary .ifZero x .zero y) .one)) :
    Proof Δ (.conj (Formula.eq x .zero).neg (.eq y .one)) := by
  have nz : Proof Δ (Formula.eq x .zero).neg := by
    refine .impIntro (.impElim (.succNotZero .zero) ?_)
    exact (PRA.under _ h.symmEq).eqTrans
      ((mapThree .ifZero assumeEq (.refl .zero) (.refl y)).eqTrans (zeroBranch _ _))
  have pos := Proof.impElim (zeroCases x) nz
  exact .conjIntro nz (((mapThree .ifZero pos (.refl .zero) (.refl y)).eqTrans
    (succBranch _ _ _)).symmEq.eqTrans h)

def finalOne {v : Term n} (h : Proof Δ (.eq (.unary finalProgram v) .one)) :
    Proof Δ (.eq v .one) := by
  have a := skipZero ((finalEquation _).symmEq.eqTrans h)
  have b := acceptZero (Proof.conjRight a)
  exact (Proof.impElim (zeroCases _) (.conjLeft a)).eqTrans (mapOne .succ (.conjLeft b))

def acceptEquation (f : Program 2) (p ctx : Term n) :
    Proof Δ (.eq (.binary (scriptAccept f) p ctx)
      (.unary finalProgram (.binary (scriptRun f) p (firstState p ctx)))) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases ctx Fin.elim0)
  exact unaryComp finalProgram _ xs (binaryComp (scriptRun f) (.proj 0) firstProgram xs
    (.equation (.proj 0 xs)) (firstEquation _ _))

def endState (f : Program 2) (p ctx : Term n) (h : Proof Δ (.eq (.binary (scriptAccept f) p ctx) .one)) :
    Proof Δ (.eq (.binary (scriptRun f) p (firstState p ctx)) .one) :=
  finalOne ((acceptEquation _ _ _).symmEq.eqTrans h)

def rules := Rule.expandProgram axiomCode

def refutationEnd (p : Term n) (h : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.eq (.binary (scriptRun rules) p (firstState p .zero)) .one) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have e : Proof Δ (.eq (.unary refuteZF p) (.binary (scriptAccept rules) p .zero)) :=
    binaryComp (scriptAccept rules) (.proj 0) (.zero 1) xs
      (.equation (.proj 0 xs)) (.equation (.zero xs))
  exact endState _ _ _ (e.symmEq.eqTrans h)

def denied (a : Term n) :=
  Term.binary .nodeCode (.binary .nodeCode (.unary .succ .one) a) .zero

def proofEnd (p a : Term n) (h : Proof Δ (.eq (.binary checkZF p a) .one)) :
    Proof Δ (.conj (Formula.eq (.binary scopedZF .zero a) .zero).neg
      (.eq (.binary (scriptRun rules) p (firstState p (denied a))) .one)) := by
  let xs : Fin 2 → Term n := Fin.cases p (Fin.cases a Fin.elim0)
  let negCode := nodeCode.apply₂ (nodeCode.apply₂ (constNat 1 2) (.proj 0)) (.zero 1)
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) ys) .zero) := .equation (.zero ys)
  have den : Proof Δ (.eq (.unary negCode a) (denied a)) :=
    binaryComp .nodeCode _ _ ys (binaryComp .nodeCode _ (.proj 0) ys
      (unaryComp .succ _ ys (unaryComp .succ _ ys z)) (.equation (.proj 0 ys))) z
  have ha : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  have e : Proof Δ (.eq (.binary checkZF p a) (.ternary .ifZero (.binary scopedZF .zero a)
      .zero (.binary (scriptAccept rules) p (denied a)))) :=
    ternaryComp .ifZero _ (.zero 2) _ xs
      (binaryComp scopedZF (.zero 2) _ xs (.equation (.zero xs)) ha) (.equation (.zero xs))
      (binaryComp (scriptAccept rules) (.proj 0) _ xs (.equation (.proj 0 xs))
        ((unaryComp negCode _ xs ha).eqTrans den))
  have ok := skipZero (e.symmEq.eqTrans h)
  exact .conjIntro (.conjLeft ok) (endState _ _ _ (.conjRight ok))

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
