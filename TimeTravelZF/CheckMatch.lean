import TimeTravelZF.CheckRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {q : Program 2}

def pick (g xs f : Term n) := Env.get xs (Exit.pos g f)

def matched (q : Program 2) (s g xs a f : Term n) :=
  Formula.conj (Exit.selected g xs f (pick g xs f))
    (.conj (Exit.selected g a f (pick g a f)) (row q s f (pick g xs f) (pick g a f)))

def select (h : Proof Δ (aligned q s g xs a)) (hit : Proof Δ (mem g f)) :
    Proof Δ (matched q s g xs a f) := by
  have e := search hit
  have lt := Grid.inside e
  exact .conjIntro (available (replaceBound (Proof.conjLeft h).symmEq (.refl _) lt))
    (.conjIntro (available (replaceBound (Proof.conjLeft (Proof.conjRight h)).symmEq (.refl _) lt))
      (change (value e) (.refl _) (.refl _) (atRow h lt)))

def keepAt (old : Proof Δ (aligned q s g xs a)) (sub : Proof Δ (Travel.sub h g))
    (lt : Proof Δ (inRange h i)) :
    Proof Δ (atIndex q s h (Reindex.subset g h xs) (Reindex.subset g h a) i) := by
  have e := available lt
  have hit := select old (included sub e)
  exact change (.refl _) (value (atSlot e (.conjLeft hit))).symmEq
    (value (atSlot e (.conjLeft (.conjRight hit)))).symmEq (.conjRight (.conjRight hit))

def keep (old : Proof Δ (aligned q s g xs a)) (sub : Proof Δ (Travel.sub h g)) :
    Proof Δ (aligned q s h (Reindex.subset g h xs) (Reindex.subset g h a)) :=
  build (subsetSize _ _ _) (subsetSize _ _ _)
    (.impIntro (keepAt (PRA.under _ old) (PRA.under _ sub) assumeEq))

def indexMap (q : Program 2) (s g xs a : Term n) (e : Proof Δ (.eq i j))
    (h : Proof Δ (atIndex q s g xs a i)) : Proof Δ (atIndex q s g xs a j) :=
  change (mapTwo getDefault (.refl _) e) (mapTwo getDefault (.refl _) e)
    (mapTwo getDefault (.refl _) e) h

def extendAt (old : Proof Δ (aligned q s g xs a)) (new : Proof Δ (row q s f x t))
    (lt : Proof Δ (inRange (push f g) i)) :
    Proof Δ (atIndex q s (push f g) (push x xs) (push t a) i) := by
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    exact indexMap _ _ _ _ _ e.symmEq (change (Env.first _ _).symmEq (Env.first _ _).symmEq
      (Env.first _ _).symmEq (PRA.under _ new))
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    have prev := Birth.predLower (replaceBound (sizeCons _ _) (mapOne .succ e) (PRA.under _ lt))
    have bound := replaceBound (predSucc _) (.refl _) prev
    exact indexMap _ _ _ _ _ e.symmEq (change (Env.next _ _ _).symmEq (Env.next _ _ _).symmEq
      (Env.next _ _ _).symmEq (atRow (PRA.under _ old) bound))

def extend (old : Proof Δ (aligned q s g xs a)) (new : Proof Δ (row q s f x t)) :
    Proof Δ (aligned q s (push f g) (push x xs) (push t a)) :=
  build ((sizeCons _ _).eqTrans ((mapOne .succ (.conjLeft old)).eqTrans (sizeCons _ _).symmEq))
    ((sizeCons _ _).eqTrans ((mapOne .succ (.conjLeft (.conjRight old))).eqTrans (sizeCons _ _).symmEq))
    (.impIntro (extendAt (PRA.under _ old) (PRA.under _ new) assumeEq))

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
