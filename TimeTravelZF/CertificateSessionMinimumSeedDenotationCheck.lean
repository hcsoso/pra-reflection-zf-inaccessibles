import TimeTravelZF.CertificateSessionMinimumSeedDenotationVariable
import TimeTravelZF.CertificateSessionSeedSigned
import TimeTravelZF.CertificateRootIndex

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open TreeScan.Travel (fst)
open SeedDescent (Tests)

def offset (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x)))
    (ge : Proof Δ (.eq (.binary .sub d x) .zero)) :
    Proof Δ (lower m (.unary .succ (.binary .sub x d))) := by
  have eq := (addSucc (Δ := Δ) d (.binary .sub x d)).eqTrans (mapOne .succ (TreeScan.withinFromSub ge))
  have h := Template.Root.gap (TreeScan.replaceBound (.refl _) eq.symmEq lt)
  exact TreeScan.replaceBound (cancelAdd m d) (.refl _) h

def variableOkAt (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x))) :
    Proof Δ (expression (.unary .succ m) (arithmetic (cons .zero x) d)) := by
  refine casesOf (zeroCases (.binary .sub d x)) ?_ ?_
  · have ge : Proof (Formula.eq (.binary .sub d x) .zero :: Δ)
      (.eq (.binary .sub d x) .zero) := assumeEq
    exact moveExpr (freeEq _ _ ge) (freeOk (offset (PRA.under _ lt) ge))
  · exact moveExpr (localEq (a := .unary .pred (.binary .sub d x)) _ _ assumeEq) (boundOk _ _)

def check (p : Program 2) : Program 3 :=
  Expression.valid.apply₂ (p.apply₂ (.proj 2) (.proj 1)) (Program.succ.apply₁ (Program.leftCode.apply₁ (.proj 0)))

def checkEq (p : Program 2) (m d x : Term n) :
    Proof Δ (.eq (.ternary (check p) m d x)
      (.binary Expression.valid (.binary p x d) (.unary .succ (fst m)))) := by
  let xs : Fin 3 → Term n := Fin.cases m (Fin.cases d (Fin.cases x Fin.elim0))
  exact binaryComp Expression.valid _ _ xs
    (binaryComp p _ _ xs (.equation (.proj 2 xs)) (.equation (.proj 1 xs)))
    (unaryComp .succ _ xs (unaryComp .leftCode _ xs (.equation (.proj 0 xs))))

def tests : Tests := ⟨check termP,check atomP,check formP⟩

def give {p : Program 2} (h : Proof Δ (expression (.unary .succ (fst m)) (.binary p x d))) :
    Proof Δ (.eq (.ternary (check p) m d x) .one) :=
  (checkEq p m d x).eqTrans h

def take {p : Program 2} (h : Proof Δ (.eq (.ternary (check p) m d x) .one)) :
    Proof Δ (expression (.unary .succ (fst m)) (.binary p x d)) :=
  (checkEq p m d x).symmEq.eqTrans h

def laws : tests.Laws where
  variableAt h := give (variableOkAt h)
  literal h := give (moveExpr ((mapTwo termP (mapTwo .nodeCode (.refl _) h) (.refl _)).eqTrans
    (zeroEq _)) (tagOk 1 (literalOk _)))
  successor _ h := give (moveExpr (succEq _ _) (tagOk 2 (take h)))
  plus _ _ l r := give (moveExpr (addEq _ _ _) (tagOk 3 (pairOk (take l) (take r))))
  times _ _ l r := give (moveExpr (mulEq _ _ _) (tagOk 4 (pairOk (take l) (take r))))
  same _ _ l r := give (moveExpr (sameEq _ _ _) (tagOk 6 (pairOk (take l) (take r))))
  less _ _ l r := give (moveExpr (smallerEq _ _ _) (tagOk 7 (pairOk (take l) (take r))))
  atomic _ h := give (moveExpr (atomEq _ _) (take h))
  negative _ h := give (moveExpr (negEq _ _) (tagOk 8 (take h)))
  both _ _ l r := give (moveExpr (andEq _ _ _) (tagOk 9 (pairOk (take l) (take r))))
  binder _ h := give (moveExpr (exEq _ _) (tagOk 11 (take h)))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
