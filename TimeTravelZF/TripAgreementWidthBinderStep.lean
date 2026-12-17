import TimeTravelZF.TripAgreementWidthFixed

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan
namespace Compiler
open Lowering ZF.Bisimulation
open Source.Schema (single wrap addBinder universal repeatP)
open Source.Matrix (cons flipP witnessP)
open Close (allCode allScope inner outer innerEq outerEq codeZero codeStep runZero runStep first proofOf closed)


def rawValid (l d : Term n) := valid (lowered l) d
def moveRaw (e : Proof Δ (.eq l r)) (f : Proof Δ (.eq a b)) (h : Proof Δ (rawValid l a)) :
    Proof Δ (rawValid r b) := change (mapOne lowerCode e) f h

def widen (sc : Proof Δ (fitsAt k a)) (le : Proof Δ (Internal.lower d k)) :
    Proof Δ (fitsAt d a) := by
  have h := toValue sc
  exact liveEq (scopeOpen d a _ (.refl _)).symmEq
    (scopedBy (needLive h) (extendBound (incBound le) (slotBound h)))

variable {xs : Fin 2 → Term n} {P V U B : Program 2}

def weaken (e : Proof Δ (.eq (.app P xs) l)) (V : Program 2) (ok : Proof Δ (rawValid l d)) :
    Proof Δ (rawValid (.app (Source.weakenP P V) xs) d) := by
  have c := unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq e))
  have z := buildCell 1 (fixedEq 1 c) (q := V) (.refl _) e (numeralEquation xs 0)
  exact change ((mapOne lowerCode z).eqTrans (TreeScan.lowerPass 1 (by decide) _ _ _)).symmEq
    (.refl _) (keep ok)

def flip (e : Proof Δ (.eq (.app P xs) x)) (V : Program 2)
    (fit : Proof Δ (ObjectWalk.DiagonalRead.accepts d x))
    (ok : Proof Δ (rawValid (.app B xs) d)) :
    Proof Δ (rawValid (.app (flipP P V B) xs) d) := by
  have h := weaken (P := B) (xs := xs) (.refl _) (cons P V) ok
  have out := buildCell 1 (fixedEq 5 e) (q := V) (.refl _) (u := Source.weakenP B (cons P V))
    (.refl _) (numeralEquation xs 0)
  exact change ((mapOne lowerCode out).eqTrans (lowerNeg _ _ _)).symmEq (.refl _)
    (cut fit h (terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)))

def binder (e : Proof Δ (.eq (.app P xs) a)) (child : Proof Δ (.eq (.app B xs) l))
    (sc : Proof Δ (fitsAt (.unary .succ d) a)) (ok : Proof Δ (rawValid l (.unary .succ d))) :
    Proof Δ (rawValid (.app (addBinder P B) xs) d) := by
  have neg := fixedEq 2 e
  have ex := fixedEq 4 neg
  have body := unaryComp (Source.render templates) _ xs neg
  have top := unaryComp (Source.render templates) _ xs ex
  let bodyP := (Source.render templates).apply₁ (fixed 2 P)
  let lift := (Source.render templates).apply₁ (formulaLift.apply₁ (fixed 4 (fixed 2 P)))
  let innerP := Source.weakenP B (cons bodyP (single lift))
  have kid := weaken child (cons bodyP (single lift)) ok
  have out := buildCell 1 (fixedEq 6 body) (Close.singletonEq top)
    (u := innerP) (.refl _) (numeralEquation xs 0)
  have prior := change ((mapOne lowerCode out).eqTrans (lowerWitness _ _ _)).symmEq
    (.refl _) (witness kid)
  exact flip top _ (render (Close.scopeStep sc)) prior

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
