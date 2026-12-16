import TimeTravelZF.CheckSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

/-- q receives a formula, its physical value and its annotation, with a
common parameter for the current board and any outer bindings. -/
def inspect (q : Program 2) : Program 2 :=
  let l := fun a : Program 2 => leftCode.apply₁ a
  let r := fun a : Program 2 => rightCode.apply₁ a
  let get := fun a : Program 2 => getDefault.apply₂ a (.proj 0)
  let data := r (.proj 1)
  q.apply₂ (pairCode.apply₂ (get (l data))
    (pairCode.apply₂ (get (l (r data))) (get (r (r data))))) (l (.proj 1))

def bundle (s g xs a : Term n) := pair s (pair g (pair xs a))
def row (q : Program 2) (s f x t : Term n) :=
  Formula.eq (.binary q (pair f (pair x t)) s) .one

def atIndex (q : Program 2) (s g xs a i : Term n) :=
  row q s (Env.get g i) (Env.get xs i) (Env.get a i)

def aligned (q : Program 2) (s g xs a : Term n) :=
  Formula.conj (.eq (size xs) (size g)) (.conj (.eq (size a) (size g))
    (passes (inspect q) (size g) (bundle s g xs a)))

def inspectEq (q : Program 2) (s g xs a i : Term n) :
    Proof Δ (.eq (.binary (inspect q) i (bundle s g xs a))
      (.binary q (pair (Env.get g i) (pair (Env.get xs i) (Env.get a i))) s)) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (bundle s g xs a) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have data : Proof Δ (.eq (.app (.proj 1) ys) (bundle s g xs a)) := .equation (.proj 1 ys)
  have cells := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ ys cells).eqTrans (pairFields.right _ _)
  have f := (unaryComp .leftCode _ ys cells).eqTrans (pairFields.left _ _)
  have x := (unaryComp .leftCode _ ys tail).eqTrans (pairFields.left _ _)
  have t := (unaryComp .rightCode _ ys tail).eqTrans (pairFields.right _ _)
  exact binaryComp q _ _ ys (binaryComp .pairCode _ _ ys (binaryComp getDefault _ _ ys f idx)
    (binaryComp .pairCode _ _ ys (binaryComp getDefault _ _ ys x idx)
      (binaryComp getDefault _ _ ys t idx)))
    ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))

variable {q : Program 2}

def atRow (h : Proof Δ (aligned q s g xs a)) (lt : Proof Δ (inRange g i)) :
    Proof Δ (atIndex q s g xs a i) :=
  (inspectEq _ _ _ _ _ _).symmEq.eqTrans (read (.conjRight (.conjRight h)) lt)

def change {f' x' t' : Term n} (ef : Proof Δ (.eq f f')) (ex : Proof Δ (.eq x x'))
    (et : Proof Δ (.eq t t')) (h : Proof Δ (row q s f x t)) : Proof Δ (row q s f' x' t') :=
  (mapTwo q (mapTwo .pairCode ef.symmEq (mapTwo .pairCode ex.symmEq et.symmEq)) (.refl _)).eqTrans h

def build (len : Proof Δ (.eq (size xs) (size g))) (ann : Proof Δ (.eq (size a) (size g)))
    (test : let i := witness (inspect q) (size g) (bundle s g xs a)
            Proof Δ (.imp (inRange g i) (atIndex q s g xs a i))) :
    Proof Δ (aligned q s g xs a) :=
  .conjIntro len (.conjIntro ann (certify (.impIntro
    ((inspectEq _ _ _ _ _ _).eqTrans (.impElim (PRA.under _ test) assumeEq)))))

def initial (q : Program 2) (s : Term n) : Proof Δ (aligned q s .zero .zero .zero) :=
  .conjIntro (.refl _) (.conjIntro (.refl _)
    ((mapTwo (check (inspect q)) sizeNil (.refl _)).eqTrans (empty _ _)))

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
