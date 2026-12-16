import TimeTravelZF.ArchiveAdapter

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Entries

def step (q : Program 2) : Program 2 :=
  q.apply₂ (getDefault.apply₂ (leftCode.apply₁ (.proj 1)) (.proj 0)) (rightCode.apply₁ (.proj 1))

def allAt (q : Program 2) (g s : Term n) := passes (step q) (size g) (pair g s)
def valid (q : Program 2) (s x : Term n) := Formula.eq (.binary q x s) .one

variable {q : Program 2}

def stepEq (q : Program 2) (s : Term n) (e : Proof Δ (Travel.slot g i x)) :
    Proof Δ (.eq (.binary (step q) i (pair g s)) (.binary q x s)) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (pair g s) Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (pair g s)) := .equation (.proj 1 ys)
  have data := (unaryComp .leftCode _ ys b).eqTrans (pairFields.left _ _)
  exact binaryComp q _ _ ys ((binaryComp getDefault _ _ ys data a).eqTrans (value e))
    ((unaryComp .rightCode _ ys b).eqTrans (pairFields.right _ _))

def get (old : Proof Δ (allAt q g s)) (e : Proof Δ (Travel.slot g i x)) :
    Proof Δ (valid q s x) :=
  (stepEq q s e).symmEq.eqTrans (Inputs.read old (Grid.inside e))

def nil (q : Program 2) (s : Term n) : Proof Δ (allAt q .zero s) :=
  (mapTwo (check (step q)) sizeNil (.refl _)).eqTrans (Inputs.empty _ _)

def build (test : let i := witness (step q) (size g) (pair g s)
                  Proof Δ (.imp (inRange g i) (valid q s (Env.get g i)))) :
    Proof Δ (allAt q g s) :=
  certify (.impIntro ((stepEq _ _ (available assumeEq)).eqTrans
    (.impElim (PRA.under _ test) assumeEq)))

def addAt (old : Proof Δ (allAt q g s)) (new : Proof Δ (valid q s x))
    (lt : Proof Δ (inRange (snoc g x) i)) :
    Proof Δ (valid q s (Env.get (snoc g x) i)) := by
  have le := replaceBound (predSucc _) (.refl _)
    (Birth.predLower (replaceBound (Birth.length _ _) (.refl _) lt))
  refine casesOf (P := Internal.lower i (size g)) (Q := upper i (size g))
    (Internal.compare i (size g)) ?_ ?_
  · have eq := PairRange.antisymm (PRA.under (Internal.lower i (size g)) le) assumeEq
    have hit := (mapTwo Lists.lookup (.refl _) eq.symmEq).eqTrans (Birth.last g x)
    exact (mapTwo q (value hit) (.refl _)).eqTrans (PRA.under _ new)
  · have hit := available (i := i) (g := g) (Δ := upper i (size g) :: Δ) (PairRange.strictBound assumeEq)
    exact (mapTwo q (value (Birth.keep x hit)) (.refl _)).eqTrans (get (PRA.under _ old) hit)

def append (old : Proof Δ (allAt q g s)) (new : Proof Δ (valid q s x)) :
    Proof Δ (allAt q (snoc g x) s) :=
  build (.impIntro (addAt (PRA.under _ old) (PRA.under _ new) assumeEq))

def move (old : Proof Δ (allAt q g s))
    (f : ∀ {Γ : List (Formula n)} {x : Term n}, Proof Γ (valid q s x) → Proof Γ (valid q t x)) :
    Proof Δ (allAt q g t) :=
  build (.impIntro (f (get (PRA.under _ old) (available assumeEq))))

end Entries

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
