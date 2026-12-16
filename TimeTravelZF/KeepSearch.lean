import TimeTravelZF.ExitDouble

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def found (g a : Term n) := Travel.slot g (pos g a) a

def foundHead (g : Term n) (e : Proof Δ (.eq x a)) : Proof Δ (found (push x g) a) := by
  have i := (mapTwo findSlot (mapTwo .nodeCode e (.refl g)) (.refl a)).eqTrans (posHit g a)
  exact (mapTwo Lists.lookup (mapTwo .nodeCode e (.refl g)) i).eqTrans (lookupFirst _ _)

def foundTail (x : Term n) (h : Proof Δ (found g a)) : Proof Δ (found (push x g) a) := by
  refine Orient.split (.eq x a) ?_ ?_
  · exact foundHead g assumeEq
  · have ne : Proof ((Formula.eq x a).neg :: Δ) (Formula.eq x a).neg := .logical (.premise .zero)
    exact (mapTwo Lists.lookup (.refl _) (posMiss g ne)).eqTrans
      ((lookupSame (dropCons _ _ _)).eqTrans (PRA.under _ h))

def searchLaw : Law where
  claim g a _ := .imp (mem g a) (found g a)
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [mem,found,Travel.slot,pos,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_unary]

def searchRules : searchLaw.Rules where
  nil a _ := .impIntro (.absurd (.impElim (Grid.nilFalse a) assumeEq))
  cons := by
    intro m Γ x g a b ih
    refine .impIntro (Grid.splitMem (x := x) (g := g) (a := a) assumeEq
      (.impIntro (foundHead g assumeEq)) (.impIntro ?_))
    exact foundTail x (.impElim (PRA.under _ (PRA.under _ ih)) assumeEq)

def search (h : Proof Δ (mem g a)) : Proof Δ (found g a) :=
  .impElim (searchLaw.prove searchRules g a .zero) h

def grab : Program 2 :=
  readSlot.apply₃ (leftCode.apply₁ (.proj 1)) (rightCode.apply₁ (.proj 1)) (.proj 0)

def subset (g h xs : Term n) := Term.ternary selectSlots g h xs

def subsetEq (g h xs : Term n) :
    Proof Δ (.eq (subset g h xs) (mapped grab h (pair g xs))) := by
  let ys := input g h xs
  exact binaryComp (Lists.transform grab) (.proj 1) _ ys (.equation (.proj 1 ys))
    (binaryComp .pairCode (.proj 0) (.proj 2) ys (.equation (.proj 0 ys)) (.equation (.proj 2 ys)))

def grabEq (g xs a : Term n) : Proof Δ (.eq (.binary grab a (pair g xs)) (Exit.get g xs a)) := by
  let ys : Fin 2 → Term n := Fin.cases a (Fin.cases (pair g xs) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair g xs)) := .equation (.proj 1 ys)
  exact ternaryComp readSlot _ _ _ ys
    ((unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _))
    ((unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)) p

def atSlot (idx : Proof Δ (Travel.slot h i a)) (src : Proof Δ (selected g xs a b)) :
    Proof Δ (Travel.slot (subset g h xs) i b) :=
  (mapTwo Lists.lookup (subsetEq g h xs) (.refl _)).eqTrans
    ((mappedSlot grab (pair g xs) idx).eqTrans (mapOne .succ ((grabEq _ _ _).eqTrans (getEq src))))

def retain (hit : Proof Δ (mem h a)) (src : Proof Δ (selected g xs a b)) :
    Proof Δ (selected h (subset g h xs) a b) :=
  atSlot (search hit) src

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
