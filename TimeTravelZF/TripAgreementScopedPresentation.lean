import TimeTravelZF.TripAgreementScopedTrigger

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
open TriggerKeys (swapFirst)

/-- A scoped source formula whose direct embedding is the target.
The source code is a term of PRA, so the construction is uniform. -/
structure Presentation (Δ : List (Formula n)) (d f : Term n) where
  code : Term n
  scope : Proof Δ (fitsAt d code)
  eq : Proof Δ (.eq f (embedded code))

def Presentation.join (A : Presentation Δ d a) (B : Presentation Δ d b) :
    Presentation Δ d (targetJoin a b) :=
  ⟨sourceJoin A.code B.code,formJoin A.scope B.scope,
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode A.eq B.eq)).eqTrans (embedJoin _ _).symmEq⟩

def Presentation.neg (A : Presentation Δ d a) : Presentation Δ d (tagTerm 8 a) :=
  ⟨negCode A.code,liveEq (negScope _ _).symmEq A.scope,
    (mapTwo .nodeCode (.refl _) A.eq).eqTrans (embedNeg _).symmEq⟩

def Presentation.bind (A : Presentation Δ (.unary .succ d) a) : Presentation Δ d (tagTerm 10 a) :=
  ⟨existsCode A.code,formExists A.scope,
    (mapTwo .nodeCode (.refl _) A.eq).eqTrans (embedExists _).symmEq⟩

def member (lt : Proof Δ (Internal.lower d (.unary .succ a))) : Presentation Δ d (joinCode 1 .zero a) :=
  ⟨joinCode 1 .zero a,Clauses.atomScope 1 (by decide)
    (extendBound lt (incBound (fitOfGap (zeroAdd _)))) lt,Rename.embedAtom 1 (by decide) _ _ |>.symmEq⟩

def Presentation.check (A : Presentation Δ (size x) f) (rows : Proof Δ (Rows.done s g x y)) :
    Proof Δ (Joint.valid f f s x y) :=
  equality A.eq (fromRows rows A.scope)

def swapBound : Raise.Bound swapFirst 1 := by
  intro m Γ x b
  let ys : Fin 2 → Term m := Fin.cases x (Fin.cases b Fin.elim0)
  have h : Proof Γ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have e := binaryComp .sub _ _ ys (numeralEquation ys 2) h
  have t := ternaryComp .ifZero _ _ _ ys e (unaryComp .succ _ ys h) (numeralEquation ys 0)
  have q := ternaryComp .ifZero _ _ _ ys h (numeralEquation ys 1) t
  exact replaceBound (.refl _) q.symmEq (Raise.choiceBound _ (Raise.pad x 1)
    (Raise.choiceBound _ (replaceBound (Raise.addBump x 1).symmEq (.refl _) (withinSelf _))
      (fitOfGap (zeroAdd _))))

def matrix (sc : Proof Δ (fitsAt d c)) :
    Presentation Δ (.unary .succ d) (.unary (TriggerKeys.matrix swapFirst) c) := by
  let ys : Fin 1 → Term n := Fin.cases c Fin.elim0
  have e := binaryComp (Δ := Δ) (formulaRename swapFirst) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact ⟨.binary (formulaRename swapFirst) c .zero,
    liveEq (mapTwo scopedZF (Raise.addBump d 1) (.refl _)) (Raise.scope swapBound .zero sc),
    unaryComp TriggerKeys.embedCode _ ys e⟩
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
