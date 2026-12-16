import TimeTravelZF.TripAgreementFusionSlot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}

/-- A zero tag includes raw zero. Filling rebuilds a literal even
when the input itself cannot be recovered from its head and tail. -/
def literal (r : Term n) (e : Proof Δ (.eq (hd a) .zero)) :
    Proof Δ (.eq (fillAt r a) (tagTerm 0 (tl a))) := by
  let ts := Partial.inputs keepValue replaceIndex a r
  have i := Partial.first (Δ := Δ) keepValue replaceIndex a r
  have j : Proof Δ (.eq (.app (.proj 2) ts) r) := .equation (.proj 2 ts)
  let us : Fin 2 → Term n := Fin.cases (tl a) (Fin.cases r Fin.elim0)
  refine (courseEquation (Partial.step keepValue replaceIndex) a r).eqTrans ?_
  unfold Partial.step
  exact takeLt 0 _ ((firstEq i).eqTrans e) ((binaryComp keepValue _ _ ts (moreEq i) j).eqTrans
    (fixedEq 0 (.equation (.proj 0 us))))

def incAt (a : Term n) :=
  Term.ternary .ifZero (hd a) (tagTerm 0 (.unary .succ (tl a))) (tagTerm 2 a)
def binAt (m : Bool) (a b : Term n) :=
  let node := joinCode (Partial.key m) a b
  let value := tagTerm 0 (.binary (Partial.op m) (tl a) (tl b))
  Term.ternary .ifZero (hd a) (.ternary .ifZero (hd b) value node) node

def incOut (e : Proof Δ (.eq (.app P ys) a)) :
    Proof Δ (.eq (.app (incP P) ys) (incAt a)) :=
  ternaryComp .ifZero _ _ _ ys (firstEq e)
    (fixedEq 0 (unaryComp .succ _ ys (moreEq e))) (fixedEq 2 e)

def binOut (m : Bool) (e : Proof Δ (.eq (.app P ys) a)) (h : Proof Δ (.eq (.app Q ys) b)) :
    Proof Δ (.eq (.app (combineP m P Q) ys) (binAt m a b)) := by
  have node := fixedEq (Partial.key m) (binaryComp .pairCode _ _ ys e h)
  exact ternaryComp .ifZero _ _ _ ys (firstEq e) (ternaryComp .ifZero _ _ _ ys (firstEq h)
    (fixedEq 0 (binaryComp (Partial.op m) _ _ ys (moreEq e) (moreEq h))) node) node

def incNode (e : Proof Δ (.eq (fillAt r a) x)) :
    Proof Δ (.eq (fillAt r (tagTerm 2 a)) (incAt x)) := by
  have k := Partial.index (Δ := Δ) keepValue replaceIndex 2 a r
  have u := Partial.get (Partial.data (Δ := Δ) keepValue replaceIndex 2 a r) (bodySmaller _ _)
  exact (courseEquation (Partial.step keepValue replaceIndex) _ r).eqTrans
    (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k (incOut (u.eqTrans e)))))

def binNode (m : Bool) (e : Proof Δ (.eq (fillAt r a) x)) (h : Proof Δ (.eq (fillAt r b) y)) :
    Proof Δ (.eq (fillAt r (joinCode (Partial.key m) a b)) (binAt m x y)) := by
  let ts := Partial.inputs keepValue replaceIndex (joinCode (Partial.key m) a b) r
  have k := Partial.index (Δ := Δ) keepValue replaceIndex (Partial.key m) (pair a b) r
  have p := Partial.data (Δ := Δ) keepValue replaceIndex (Partial.key m) (pair a b) r
  have l := Partial.get ((unaryComp .leftCode _ ts p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have z := Partial.get ((unaryComp .rightCode _ ts p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have out := binOut m (l.eqTrans e) (z.eqTrans h)
  refine (courseEquation (Partial.step keepValue replaceIndex) _ r).eqTrans ?_
  cases m
  · exact skipLt 1 2 _ k (skipLt 2 1 _ k (skipLt 3 0 _ k (takeLt 3 _ k out)))
  · exact skipLt 1 3 _ k (skipLt 2 2 _ k (skipLt 3 1 _ k (skipLt 4 0 _ k out)))
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
