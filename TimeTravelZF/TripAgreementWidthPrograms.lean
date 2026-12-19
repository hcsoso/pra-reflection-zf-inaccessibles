import TimeTravelZF.TripAgreementWidthFamily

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


namespace Emit
open ObjectWalk.DiagonalRead (accepts widthTest)
variable {xs : Fin 2 → Term n} {U V P Q G : Program 2}

def endAt {j : Nat} (U G : Program 2) (xs : Fin 2 → Term n) (d : Term n)
    (h1 : j ≠ 1) (h2 : j ≠ 2) (h3 : j ≠ 3) (h6 : j ≠ 6) (h7 : j ≠ 7)
    (h18 : j ≠ 18 := by decide) (h19 : j ≠ 19 := by decide) (h8 : j ≠ 8 := by decide) :
    Proof Δ (rawValid (.app (cellP 0 (fixed j U) G (constNat 2 0) (constNat 2 0)) xs) d) := by
  have z := numeralEquation (Δ := Δ) xs 0
  have eq := buildCell 0 (fixedEq j (.refl (.app U xs))) (.refl (.app G xs)) z z
  exact change ((mapOne lowerCode eq).eqTrans (lowerLeaf _ _)).symmEq (.refl _)
    (terminal _ _ _ _ _ _ h1 h2 h3 h6 h7 h18 h19 h8)

def scopedEnd {j : Nat} (G : Program 2) (eq : Proof Δ (.eq (.app U xs) a))
    (proof : Proof Δ (valid (Separate.Leaf.cell j a (.app G xs)) d)) :
    Proof Δ (rawValid (.app (cellP 0 (fixed j U) G (constNat 2 0) (constNat 2 0)) xs) d) := by
  have z := numeralEquation (Δ := Δ) xs 0
  have e := buildCell 0 (fixedEq j eq) (.refl (.app G xs)) z z
  exact change ((mapOne lowerCode e).eqTrans (lowerLeaf _ _)).symmEq (.refl _) proof

def clash (U G : Program 2) (xs : Fin 2 → Term n) (d : Term n) :
    Proof Δ (rawValid (.app (clashP U G) xs) d) :=
  endAt (j := 0) U G xs d (by decide) (by decide) (by decide) (by decide) (by decide)

def cutAt (G : Program 2) (sc : Proof Δ (accepts d (.app U xs)))
    (left : Proof Δ (rawValid (.app P xs) d)) (right : Proof Δ (rawValid (.app Q xs) d)) :
    Proof Δ (rawValid (.app (cutP U G P Q) xs) d) := by
  have eq := buildCell 3 (fixedEq 2 (Proof.refl (Δ := Δ) (.app U xs))) (.refl (.app G xs))
    (.refl (.app P xs)) (.refl (.app Q xs))
  exact change ((mapOne lowerCode eq).eqTrans (lowerCut _ _ _ _)).symmEq (.refl _) (cut sc left right)

def unpackAt (U V G : Program 2) (child : Proof Δ (rawValid (.app P xs) d)) :
    Proof Δ (rawValid (.app (Source.Matrix.unpackP U V G P) xs) d) := by
  have e := buildCell 1 (fixedEq 3 (binaryComp .pairCode U V xs (Proof.refl (Δ := Δ) _) (.refl _)))
    (.refl (.app G xs)) (.refl (.app P xs)) (numeralEquation xs 0)
  exact change ((mapOne lowerCode e).eqTrans (TreeScan.lowerPass 3 (by decide) _ _ _)).symmEq
    (.refl _) (unpack child)

def witnessAt (U G : Program 2) (child : Proof Δ (rawValid (.app P xs) (.unary .succ d))) :
    Proof Δ (rawValid (.app (witnessP U G P) xs) d) := by
  have e := buildCell 1 (fixedEq 6 (Proof.refl (Δ := Δ) (.app U xs))) (.refl (.app G xs))
    (.refl (.app P xs)) (numeralEquation xs 0)
  exact change ((mapOne lowerCode e).eqTrans (lowerWitness _ _ _)).symmEq (.refl _) (witness child)

def split (G : Program 2) (L : Proof Δ (accepts d (.app U xs))) (R : Proof Δ (accepts d (.app V xs)))
    (left : Proof Δ (rawValid (.app P xs) d)) (right : Proof Δ (rawValid (.app Q xs) d)) :
    Proof Δ (rawValid (.app (Source.Clause.branch U V G P Q) xs) d) := by
  have e := buildCell 2 (fixedEq 4 (binaryComp .pairCode U V xs (Proof.refl (Δ := Δ) _) (.refl _)))
    (.refl (.app G xs)) (.refl (.app P xs)) (.refl (.app Q xs))
  exact change ((mapOne lowerCode e).eqTrans (lowerSplitEq _ _ _ _ _)).symmEq (.refl _)
    (cut L (cut R (terminal (j := 4) _ _ _ _ _ _ (by decide) (by decide) (by decide)
      (by decide) (by decide)) (keep right)) left)

def double (G : Program 2) (fit : Proof Δ (accepts d (.app U xs)))
    (child : Proof Δ (rawValid (.app P xs) d)) :
    Proof Δ (rawValid (.app (cellP 1 (fixed 5 U) G P (constNat 2 0)) xs) d) := by
  have e := buildCell 1 (fixedEq 5 (Proof.refl (Δ := Δ) (.app U xs))) (.refl (.app G xs))
    (.refl (.app P xs)) (numeralEquation xs 0)
  exact change ((mapOne lowerCode e).eqTrans (lowerNeg _ _ _)).symmEq (.refl _)
    (cut fit child (terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide)))

def instanceAt (U G : Program 2) (slot : Proof Δ (.eq (.app V xs) i))
    (lt : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (TreeScan.ctx (lowered (.app P xs))) (deniedCtx a (.app G xs))))
    (fit : Proof Δ (accepts d a)) (child : Proof Δ (rawValid (.app P xs) d)) :
    Proof Δ (rawValid (.app (Source.Clause.openP U V G P) xs) d) := by
  have e := buildCell 1 (fixedEq 7 (binaryComp .pairCode _ _ xs (.refl (.app U xs)) slot))
    (.refl (.app G xs)) (.refl (.app P xs)) (numeralEquation xs 0)
  have out := (mapOne lowerCode e).eqTrans (Inst.lowerInstance (l := .app P xs) eq)
  exact change out.symmEq (.refl _) (cut fit
    (WidthScan.instanceAt (replaceBound (.refl _) (mapOne .succ (pairFields.right _ _).symmEq) lt)) child)

end Emit
end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
