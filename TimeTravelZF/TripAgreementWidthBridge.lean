import TimeTravelZF.TripAgreementWidthSeparate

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
open Source.Matrix (cons)
open Source.Schema (single)
open Source.Clause (extend)
open ObjectWalk.DiagonalRead (accepts)
variable {U V W H P Q : Program 2}

def bridgeWidth (a k : Term n)
    (ex : Proof Δ (accepts d (.binary (fixed 10 U) a k)))
    (body : Proof Δ (accepts (.unary .succ d) (.binary (bodyP V) a k)))
    (rawOK : Proof Δ (rawValid (.binary P a k) d))
    (comparison : Proof Δ (rawValid (.binary Q a k) (.unary .succ d))) :
    Proof Δ (rawValid (.binary (Source.Schema.bridge U W V H P Q) a k) d) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases k Fin.elim0)
  let C := Separate.childCtx U H
  let G := extend (bodyP V) C
  let op := fixed 1 (rightCode.apply₁ (rightCode.apply₁ (tagP Q)))
  have e := (lowerContext (Δ := Δ) (.binary (Source.weakenP Q G) a k)).eqTrans
    ((Stock.cellContextEq 1 op G Q (constNat 2 0) a k).eqTrans
      (binaryComp .nodeCode _ C xs (fixedEq 8 (Proof.refl (.app (bodyP V) xs))) (.refl _)))
  have here : Proof Δ (Internal.lower (.unary .succ d) .one) := incBound (fitOfGap (zeroAdd d))
  have child := Emit.instanceAt H C (numeralEquation xs 0) here e body
    (weaken (P := Q) (xs := xs) (.refl _) G comparison)
  let g := Separate.goal V
  let left := cons U (cons W (Separate.goal (fixed 10 H)))
  exact Emit.cutAt g ex
    (Emit.witnessAt U (cons (fixed 10 U) g)
      (weaken (P := Separate.child U V H Q) (xs := xs) (.refl _) left child))
    (weaken (P := P) (xs := xs) (.refl _) (extend (fixed 10 U) g) rawOK)

def SeparationComparison :=
  ∀ {m : Nat} {Γ : List (Formula m)} (d k a : Term m),
    Proof Γ (fitsAt (Ax.limit 7 k) a) →
    Proof Γ (rawValid (.binary Source.Family.comparisonOut.p a k)
      (.unary .succ (.unary .succ (plus d k))))

def separationBody (comparison : SeparationComparison) : Base 7 Source.Family.separationBase := by
  intro m Γ d k a sc
  let xs : Fin 2 → Term m := Fin.cases a (Fin.cases k Fin.elim0)
  have bound : Proof Γ (Internal.lower (plus d k) k) := fitOfGap (addComm k d)
  have ext := liveEq (mapTwo scopedZF (.refl _) (Separate.outside a)) (Raise.separation sc)
  have valid := existsScope (widen ext (incBound bound))
  have src := (Close.innerEq (Δ := Γ) Close.sep a k).eqTrans (Separate.outside a)
  have eq := Separate.bodyEq ((unaryComp (Source.render templates) _ xs src).eqTrans (renderExists _))
  exact bridgeWidth (V := Separate.target) (H := Separate.shifted) (W := Source.Schema.liftRaw (.proj 0))
    a k (extractedWidth d k a sc) (recodeForm eq (render valid))
    (rawSeparation d k a sc) (comparison d k a sc)

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
