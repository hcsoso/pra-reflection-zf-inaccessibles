import TimeTravelZF.BoundaryPrefixProof
import TimeTravelZF.OrientSelect
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan

def productive (u : Term n) := Formula.conj (good u) (nonzeroTerm (.unary Lists.size u))

def goodEq (e : Proof Δ (.eq a b)) (ok : Proof Δ (good a)) : Proof Δ (good b) :=
  (mapTwo rebuild (mapOne Lists.size e.symmEq) e.symmEq).eqTrans (ok.eqTrans e)

def productiveEq (e : Proof Δ (.eq a b)) (ok : Proof Δ (productive a)) :
    Proof Δ (productive b) :=
  .conjIntro (goodEq e (.conjLeft ok)) (liveEq (mapOne Lists.size e) (.conjRight ok))

def productiveNode (x t : Term n) (ok : Proof Δ (good t)) :
    Proof Δ (productive (.binary .nodeCode x t)) :=
  .conjIntro (goodCons x t ok) (liveEq (sizeCons x t).symmEq (.succNotZero _))

def single {k : Nat} (x : Program k) (xs : Fin k → Term n) :
    Proof Δ (productive (.app (nodeCode.apply₂ x (constNat k 0)) xs)) :=
  productiveEq (binaryComp .nodeCode x (constNat k 0) xs (.refl _) (numeralEquation xs 0)).symmEq
    (productiveNode _ _ goodNil)

def drawShape {k : Nat} (x c d : Program k) (xs : Fin k → Term n) :
    let nil := constNat k 0
    Proof Δ (productive (.app (nodeCode.apply₂ x (ifOne c (nodeCode.apply₂ d nil) nil)) xs)) := by
  let tail := ifOne c (nodeCode.apply₂ d (constNat k 0)) (constNat k 0)
  have tailOK : Proof Δ (good (.app tail xs)) := by
    refine TreeScan.Orient.split (.eq (.app c xs) .one) ?_ ?_
    · exact goodEq (TreeScan.Orient.selectYes assumeEq (.refl _)).symmEq (.conjLeft (single d xs))
    · exact goodEq (TreeScan.Orient.selectNo (.logical (.premise .zero))
        (numeralEquation xs 0)).symmEq goodNil
  exact productiveEq (binaryComp .nodeCode x tail xs (.refl _) (.refl _)).symmEq
    (productiveNode _ _ tailOK)

def chunk (s a : Term n) : Proof Δ (productive (.binary Zero.PR.chunkCode s a)) := by
  let xs : Fin 2 → Term n := Fin.cases s (Fin.cases a Fin.elim0)
  let off := pred.apply₁ (.proj 1 : Program 2)
  let tag := leftCode.apply₁ off
  let pay := rightCode.apply₁ off
  let draw := Zero.PR.drawTape.apply₂ (.proj 0) pay
  let trip := Zero.PR.tripTape.apply₁ pay
  let x := Term.app tag xs
  refine casesOf (P := .eq x .zero) (Q := .eq x (.unary .succ (.unary .pred x))) (zeroCases x) ?_ ?_
  · let ys : Fin 2 → Term n := Fin.cases (.app (.proj 0) xs) (Fin.cases (.app pay xs) Fin.elim0)
    have ok : Proof Δ (productive (.app Zero.PR.drawTape ys)) := by
      unfold Zero.PR.drawTape
      exact drawShape _ _ _ _
    exact productiveEq (takeZero tag draw trip xs assumeEq
      (binaryComp Zero.PR.drawTape (.proj 0) pay xs (.refl _) (.refl _))).symmEq (PRA.under _ ok)
  · let ys : Fin 1 → Term n := Fin.cases (.app pay xs) Fin.elim0
    have ok : Proof Δ (productive (.app Zero.PR.tripTape ys)) := by
      unfold Zero.PR.tripTape
      exact single _ _
    exact productiveEq (takeSucc tag draw trip xs (i := .unary .pred x) assumeEq
      (unaryComp Zero.PR.tripTape pay xs (.refl _))).symmEq (PRA.under _ ok)

end TimeTravelZF.Inaccessible.Deduction
