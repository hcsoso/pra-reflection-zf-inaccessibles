import TimeTravelZF.ArchiveTwice

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

/-- Preserve negations and both ordered conjunction components with their grades.
Even the input zero produces a node so its tag can be read uniformly. -/
def tagTest : Program 2 := equalP hdP (constNat 2 8)
def component (q : Program 1) : Program 2 :=
  pairCode.apply₂ (readChild q) (gradeCode.apply₁ (q.apply₁ (bodyP (.proj 0))))
def pairBranch : Program 2 :=
  ifOne (equalP hdP (constNat 2 9))
    (pairCode.apply₂ (component .leftCode) (component .rightCode)) (constNat 2 0)
def branchP : Program 2 := ifOne tagTest Denials.readArg pairBranch
def shapeStep : Program 2 := nodeCode.apply₂ hdP branchP
def shape (f : Term n) := Term.unary (course shapeStep) f
def params (f : Term n) : Fin 2 → Term n :=
  Fin.cases f (Fin.cases (.unary (table shapeStep) f) Fin.elim0)

def openShape (f : Term n) :
    Proof Δ (.eq (shape f) (push (hd f) (.app branchP (params f)))) := by
  let ys := params f
  have id : Proof Δ (.eq (.app (.proj 0) ys) f) := .equation (.proj 0 ys)
  exact (Unary.courseEq shapeStep f).eqTrans (binaryComp .nodeCode _ _ ys (firstEq id) (.refl _))

def headShape (f : Term n) : Proof Δ (.eq (hd (shape f)) (hd f)) :=
  (mapOne .leftCode (mapOne .pred (openShape _))).eqTrans (headEq _ _)

def negShape (f : Term n) : Proof Δ (.eq (tl (shape (neg f))) (shape f)) := by
  let ys := params (neg f)
  have id : Proof Δ (.eq (.app (.proj 0) ys) (neg f)) := .equation (.proj 0 ys)
  have yes := Orient.equalYes ((firstEq id).eqTrans (headEq _ _)) (numeralEquation ys 8)
  have body := (moreEq id).eqTrans (tailEq _ _)
  have child := (ternaryComp .readTable _ (.proj 1) _ ys id (.equation (.proj 1 ys)) body).eqTrans
    (Unary.readBody shapeStep _ _)
  exact (mapOne .rightCode (mapOne .pred (openShape _))).eqTrans
    ((tailEq _ _).eqTrans (Orient.selectYes yes child))

def compatible (f h : Term n) :=
  Formula.conj (.eq (shape f) (shape h)) (.eq (Denials.rank f) (Denials.rank h))

def weak (e : Proof Δ (compatible f h)) : Proof Δ (agrees f h) :=
  .conjIntro ((headShape _).symmEq.eqTrans
    ((mapOne .leftCode (mapOne .pred (.conjLeft e))).eqTrans (headShape _))) (.conjRight e)

def peel (e : Proof Δ (compatible f h)) (tag : Proof Δ (.eq (hd h) (.numeral 8))) :
    Proof Δ (compatible (tl f) (tl h)) := by
  have a := tagShape ((Proof.conjLeft (weak e)).eqTrans tag)
  have b := tagShape tag
  have eq := (mapOne (course shapeStep) a.symmEq).eqTrans
    ((Proof.conjLeft e).eqTrans (mapOne (course shapeStep) b))
  exact .conjIntro ((negShape _).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred eq)).eqTrans (negShape _)))
    ((predSucc _).symmEq.eqTrans ((mapOne .pred (bodyGrade (weak e) tag)).eqTrans (predSucc _)))

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
