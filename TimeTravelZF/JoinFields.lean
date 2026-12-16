import TimeTravelZF.JoinBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering ArityProgram

def joinCode (i : Nat) (a b : Term n) := tagTerm i (.binary .pairCode a b)
def sourceJoin (a b : Term n) := joinCode 3 a b
def targetJoin (a b : Term n) := joinCode 9 a b
def joinArgs (f : Program 2) (a b : Term n) : Fin 2 → Term n :=
  let i := sourceJoin a b
  Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)

structure JoinFields (Δ : List (Formula n)) (f : Program 2) (a b : Term n)
    (tag body : Program 2) where
  code : Proof Δ (.eq (.app tag (joinArgs f a b)) (.numeral 3))
  left : Proof Δ (.eq (.app (readTable.apply₃ (.proj 0) (.proj 1) (leftCode.apply₁ body))
    (joinArgs f a b)) (.unary (course f) a))
  right : Proof Δ (.eq (.app (readTable.apply₃ (.proj 0) (.proj 1) (rightCode.apply₁ body))
    (joinArgs f a b)) (.unary (course f) b))

def joinFields (f : Program 2) (a b : Term n) {tag body : Program 2}
    (top : Proof Δ (.eq (.app tag (joinArgs f a b)) (.numeral 3)))
    (rest : Proof Δ (.eq (.app body (joinArgs f a b)) (.binary .pairCode a b))) :
    JoinFields Δ f a b tag body := by
  let xs := joinArgs f a b
  have i : Proof Δ (.eq (.app (.proj 0) xs) (sourceJoin a b)) := .equation (.proj 0 xs)
  have l := (unaryComp .leftCode _ xs rest).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ xs rest).eqTrans (pairFields.right _ _)
  exact ⟨top,(ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) l).eqTrans
    (leftRead f (.numeral 3) a b),
    (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) r).eqTrans
    (rightRead f (.numeral 3) a b)⟩

def renderFields (f : Program 2) (a b : Term n) :
    JoinFields Δ f a b (tagP (.proj 0)) (bodyP (.proj 0)) := by
  let xs := joinArgs f a b
  have i : Proof Δ (.eq (.app (.proj 0) xs) (sourceJoin a b)) := .equation (.proj 0 xs)
  exact joinFields f a b ((firstEq i).eqTrans (headEq _ _)) ((moreEq i).eqTrans (tailEq _ _))

def arityFields (a b : Term n) :
    JoinFields Δ arityStep a b (tailP.apply₁ (.proj 0)) (headP.apply₁ (.proj 0)) := by
  let xs := joinArgs arityStep a b
  have i : Proof Δ (.eq (.app (.proj 0) xs) (sourceJoin a b)) := .equation (.proj 0 xs)
  exact joinFields arityStep a b ((unaryComp tailP _ xs i).eqTrans (pairFields.tailNode _ _))
    ((unaryComp headP _ xs i).eqTrans (pairFields.headNode _ _))

def joinArity (a b : Term n) :
    Proof Δ (.eq (.unary setArity (sourceJoin a b))
      (joinValue (.unary setArity a) (.unary setArity b))) := by
  let xs := joinArgs arityStep a b
  have i : Proof Δ (.eq (.app (.proj 0) xs) (sourceJoin a b)) := .equation (.proj 0 xs)
  have h := arityFields (Δ := Δ) a b
  have prev := (unaryComp .pred _ xs h.code).eqTrans (predSucc (.numeral 2))
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  have v := ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs h.right h.left) h.left h.right
  have j := ternaryComp .ifZero _ _ _ xs h.left z (ternaryComp .ifZero _ _ _ xs h.right z v)
  refine (Unary.courseEq arityStep _).eqTrans ?_
  unfold arityStep
  exact takeSucc (.proj 0) (.zero 2) _ xs (i.eqTrans (nodeEq _ _))
    (takeSucc _ _ _ xs (i := .numeral 2) h.code (chooseTwo xs _ _ _ _ prev j))

def joinScope {d a b : Term n} (ok : Proof Δ (nonzeroTerm (.binary scopedZF d (sourceJoin a b)))) :
    Proof Δ (.conj (nonzeroTerm (.binary scopedZF d a)) (nonzeroTerm (.binary scopedZF d b))) := by
  have h := splitBound (d := d) (x := .unary setArity a) (y := .unary setArity b)
    (liveEq (scopeOpen d _ _ (joinArity a b)) ok)
  exact .conjIntro (liveEq (scopeOpen d a _ (.refl _)).symmEq (.conjLeft h))
    (liveEq (scopeOpen d b _ (.refl _)).symmEq (.conjRight h))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
