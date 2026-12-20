import TimeTravelZF.CertificateFamilyPlan

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.FamilyCode
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}
open Layout (scheme slotsFor)
variable {k : Nat} {u : Nat → Term 2} {w a b c : Term 2} {Γ : List (Formula 2)}

open TreeScan.Travel.Agreement
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest

def shallower {x y d : Term n} (lt : Proof Δ (lower x (.unary .succ y))) :
    Proof Δ (lower (WidthScan.key x (.unary .succ d)) (.unary .succ (WidthScan.key y d))) := by
  have r := WidthScan.addRight d lt
  have e := (addSucc (Δ := Δ) x (.binary .add x d)).symmEq.eqTrans
    (mapTwo .add (.refl x) (addSucc x d).symmEq)
  have h := TreeScan.extendBound (withinPrev (WidthScan.addRight (.binary .add x d) lt))
    (TreeScan.Travel.Grid.offset y r)
  exact TreeScan.Compare.smaller lt (TreeScan.replaceBound e (.refl _) (withinNext h))

def conditional (l x y : Term n) := Fuel.compose (.numeral 3) (.numeral (program .ifZero))
  (cons l (cons x (cons y .zero)))

def conditionalOk {l x y : Term n} (d : Proof Δ (symbolOk (.numeral 2) l))
    (u : Proof Δ (symbolOk (.numeral 2) x)) (v : Proof Δ (symbolOk (.numeral 2) y)) :
    Proof Δ (symbolOk (.numeral 2) (conditional l x y)) :=
  Fuel.compOk (fixedSymbol .ifZero)
    (Fuel.consVector d (Fuel.consVector u (Fuel.consVector v (Fuel.nilVector _))))
    (WidthScan.deeper (.numeral 2))

def lastField : Program 2 :=
  let R := fun x : Program 2 => rightCode.apply₁ x
  let i := leftCode.apply₁ (R (R (.proj 0)))
  R (R (R i))
def firstTest := leftCode.apply₁ lastField
def secondTest := leftCode.apply₁ (rightCode.apply₁ lastField)

def inspectCode (g : Term n) :=
  let input := Fuel.compose .one g (cons (.numeral (program (.proj (0 : Fin 2)))) .zero)
  conditional (.numeral (program firstTest))
    (conditional (.numeral (program secondTest)) (.numeral (program (.zero 2))) input)
    (.numeral (program (constNat 2 1)))

def inspectOk {g : Term n} (ok : Proof Δ (symbolOk .one g)) :
    Proof Δ (symbolOk (.numeral 2) (inspectCode g)) :=
  conditionalOk (fixedSymbol firstTest)
    (conditionalOk (fixedSymbol secondTest) (fixedSymbol (.zero 2))
      (Fuel.compOk ok (Fuel.consVector (fixedSymbol (.proj (0 : Fin 2))) (Fuel.nilVector _))
        shallower))
    (fixedSymbol (constNat 2 1))

theorem inspectEval {g : Term n} {ρ : Fin n → Nat} {test : Program 1}
    (e : Pattern.eval ρ g = program test) :
    Pattern.eval ρ (inspectCode g) = program (oldTest test) := by
  simp only [inspectCode,conditional,Fuel.compose,Pattern.consEval,Pattern.numeralEval,e]
  rfl

end TimeTravelZF.Arithmetic.Certificate.FamilyCode