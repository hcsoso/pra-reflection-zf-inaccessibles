import TimeTravelZF.TripAgreementWidthClosure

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


def family (p : Program 1) (f : Program 2) (d a k g : Term n)
    (sc : Proof Δ (fitsAt (.unary .succ k) (.unary p a)))
    (body : Proof Δ (rawValid (.binary f a k) (.unary .succ (plus d k)))) :
    Proof Δ (rawValid (.binary (Source.Schema.family (Program.Schema.allP p) f) (pair k a) g) d) := by
  have bound : Proof Δ (Internal.lower (plus d k) k) := fitOfGap (addComm k d)
  have scope := widen sc (incBound bound)
  have e := binder (innerEq p a k) (B := f) (.refl _) scope body
  have base := movePair (outerEq p a k).symmEq (.refl _) (.refl _)
    (.conjIntro (allScope scope) e)
  have done := iterate base
  exact weaken (Close.finishEq (outer p) (addBinder (inner p) f) k a g) _ (.conjRight done)

def Base (j : Nat) (f : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (d k a : Term m),
    Proof Γ (fitsAt (Ax.limit j k) a) →
    Proof Γ (rawValid (.binary f a k) (.unary .succ (plus d k)))

def separation (base : Base 7 Source.Family.separationBase) : Schema 7 :=
  fun d g k a sc => family Close.sep _ d a k g (Raise.separation sc) (base d k a sc)

def replacement (base : Base 8 Source.replacementBase) : Schema 8 :=
  fun d g k a sc => family Close.rep _ d a k g (Raise.replacement sc) (base d k a sc)

def Matrix :=
  ∀ {m : Nat} {Γ : List (Formula m)} (d x y a : Term m),
    Proof Γ (fitsAt (.unary .succ d) a) →
    Proof Γ (Internal.lower d (.unary .succ x)) →
    Proof Γ (Internal.lower d (.unary .succ y)) →
    Proof Γ (rawValid (Compare.output x y (Compare.inst a x) (Compare.inst a y)) d)

def substitution (matrix : Matrix) : Row 2 := by
  intro m Γ p d g t a b x s sc live _
  have h := Compare.inputs (.numeral 2) p d g t sc live
  have out := matrix d (firstParam p) (leftScript p) (rightScript p) h.body h.left h.right
  let xs : Fin 2 → Term m := Fin.cases p (Fin.cases g Fin.elim0)
  have param : Proof Γ (.eq (.app (.proj 0) xs) p) := .equation (.proj 0 xs)
  have i := unaryComp .leftCode _ xs param
  have rest := unaryComp .rightCode _ xs param
  have j := unaryComp .leftCode _ xs rest
  have body := unaryComp .rightCode _ xs rest
  have eq := binaryComp Source.Matrix.matrixP _ _ xs
    (binaryComp .pairCode _ _ xs (binaryComp formulaInstantiate _ _ xs body i)
      (binaryComp formulaInstantiate _ _ xs body j)) (binaryComp .pairCode _ _ xs i j)
  exact weaken eq _ out

structure Bases where
  matrix : Matrix
  sep : Base 7 Source.Family.separationBase
  rep : Base 8 Source.replacementBase

def Bases.allRows (H : Bases) : ∀ j, j < 11 → Row j :=
  rows (substitution H.matrix) (separation H.sep) (replacement H.rep)

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
