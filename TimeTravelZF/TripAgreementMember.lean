import TimeTravelZF.TripAgreementPath

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def rangeFrom (i k : Term n) :
    Proof Δ (slot (indices (plus (.unary .succ i) k)) i i) := by
  let l := Term.binary Lists.lookup (indices (plus (.unary .succ (rise i)) (.var 0))) (rise i)
  let r := Term.unary .succ (rise i)
  have h : Proof Δ ((Formula.eq l r).instantiate k) := by
    refine eqInd l r k ?_ ?_
    · simp only [l,r,indices,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup ((mapOne Lists.indices (addZero _)).eqTrans (rangeNext i))
        (rangeSize i).symmEq).eqTrans (Birth.last _ _)
    · simp only [l,r,indices,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup ((mapOne Lists.indices (addSucc _ _)).eqTrans (rangeNext _))
        (.refl _)).eqTrans (Birth.keep _ assumeEq)
  simpa only [l,r,slot,indices,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using h

def rangeSlot (h : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (slot (indices d) i i) :=
  (mapTwo Lists.lookup (mapOne Lists.indices h.symmEq) (.refl _)).eqTrans (rangeFrom _ _)

def lowerTest : Program 2 :=
  Lists.member.apply₂ (leftCode.apply₁ (.proj 1))
    (pairCode.apply₂ (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 1)))

def shiftSecond : Program 2 :=
  pairCode.apply₂ (leftCode.apply₁ (.proj 0))
    (add.apply₂ (.proj 1) (rightCode.apply₁ (.proj 0)))

def lowerEq (u g j : Term n) :
    Proof Δ (.eq (.ternary Trip.lower u g j)
      (mapped shiftSecond (chosen lowerTest (.binary Lists.zipEdges (indices (width u)) g)
        (pair (pastDown u) j)) (width u))) := by
  let ys := input u g j
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have m := unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old)
  have down := unaryComp .rightCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys old))
  have pairs := binaryComp Lists.zipEdges _ (.proj 1) ys (unaryComp Lists.indices _ ys m)
    (.equation (.proj 1 ys))
  exact binaryComp (Lists.transform shiftSecond) _ _ ys
    (binaryComp (Lists.selectBy lowerTest) _ _ ys pairs
      (binaryComp .pairCode _ (.proj 2) ys down (.equation (.proj 2 ys)))) m

def lowerPass (w : Term n) (hit : Proof Δ (mem g (pair x j))) :
    Proof Δ (passes lowerTest (pair x w) (pair g j)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair x w) (Fin.cases (pair g j) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair x w)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair g j)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  have es := (unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _)
  exact (binaryComp Lists.member _ _ ys es (binaryComp .pairCode _ _ ys l r)).eqTrans hit

def shiftedSecond (x w m : Term n) :
    Proof Δ (.eq (.binary shiftSecond (pair x w) m) (pair x (plus m w))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair x w) (Fin.cases m Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair x w)) := .equation (.proj 0 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  exact binaryComp .pairCode _ _ ys l (binaryComp .add (.proj 1) _ ys (.equation (.proj 1 ys)) r)

def lowerHit (l : Proof Δ (Internal.lower (width u) (.unary .succ x)))
    (live : Proof Δ (slot g x w)) (down : Proof Δ (mem (pastDown u) (pair x j))) :
    Proof Δ (mem (.ternary Trip.lower u g j) (pair x (plus (width u) w))) := by
  have hit := Grid.selected (lowerPass w down) (zipHit (rangeSlot l) live)
  exact (mapTwo Lists.member (lowerEq _ _ _) (shiftedSecond _ _ _).symmEq).eqTrans
    (.impElim ((mapLaw shiftSecond).prove (mapRules _) _ _ _) hit)

def memberSame (a v z : Term n)
    (l : Proof Δ (Internal.lower (width u) (.unary .succ x)))
    (mid : Proof Δ (Internal.lower (count s) (.unary .succ w)))
    (r : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (live : Proof Δ (slot (history d) x w)) (down : Proof Δ (mem (pastDown u) (pair x j)))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (same (result s a d u v j z) x (plus (width u) y)) :=
  changeMem (pasteEq _ _ _ _ _ _ _) (satPath _ (oldBound s l) (offset _ mid) (offset _ r)
    (direct (catRight _ (lowerHit l live down))) (direct (liveEdge a d u v j hit)))

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
