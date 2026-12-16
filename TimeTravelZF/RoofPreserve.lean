import TimeTravelZF.RoofGrowth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def prepared (N s x k : Term n) := Term.app Code.prepare (args N s x k)

def prepareEq (N s x k : Term n) :
    let ys := args N s x k
    let c := ifOne Code.budget (pairCode.apply₂ (.proj 0) (succ.apply₁ Code.base))
      (pairCode.apply₂ (pred.apply₁ Code.budget) Code.pin)
    Proof Δ (.eq (prepared N s x k)
      (pair (fst s) (pair (dots s) (pair (.app Code.graph ys) (.app c ys))))) := by
  let ys := args N s x k
  have st : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  exact binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys st)
    (binaryComp .pairCode _ _ ys (projections N s x k).ds
      (binaryComp .pairCode _ _ ys (.refl _) (.refl _)))

def prepareDots (N s x k : Term n) : Proof Δ (.eq (dots (prepared N s x k)) (dots s)) :=
  (mapOne .leftCode ((mapOne .rightCode (prepareEq N s x k)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def preparePages (N s x k : Term n) : Proof Δ (.eq (fst (prepared N s x k)) (fst s)) :=
  (mapOne .leftCode (prepareEq N s x k)).eqTrans (pairFields.left _ _)

def beginIns (N s x k : Term n) :
    Proof Δ (.eq (ins N (pair (prepared N s x k) x) .zero) (prepared N s x k)) :=
  (insZero _ _).eqTrans (pairFields.left _ _)

def outputCount (N s x k : Term n) :
    Proof Δ (.eq (count (output N s x k)) (plus (plus (count s) k) k)) := by
  have m := (growIns.widthEq (Δ := Δ) k (beginIns N s x k)).eqTrans
    (mapTwo .add (mapOne Lists.size (prepareDots N s x k)) (.refl _))
  exact (growLoop.widthEq k (loopZero N (mid N s x k))).eqTrans (mapTwo .add m (.refl _))

def outputSlot (N x k : Term n) (h : Proof Δ (slot (dots s) i b)) :
    Proof Δ (slot (dots (output N s x k)) i b) :=
  growLoop.points k (loopZero N (mid N s x k)) (growIns.points k (beginIns N s x k)
    ((mapTwo Lists.lookup (prepareDots N s x k) (.refl _)).eqTrans h))

def outputPage (N x k : Term n) (h : Proof Δ (slot (fst s) i b)) :
    Proof Δ (slot (fst (output N s x k)) i b) :=
  growLoop.pages k (loopZero N (mid N s x k)) (growIns.pages k (beginIns N s x k)
    ((mapTwo Lists.lookup (preparePages N s x k) (.refl _)).eqTrans h))

variable {past pivot : Term n}

def preserve (x k : Term n) (h : Reserve Δ N s y t i b c past pivot r) :
    Reserve Δ N (output N s x k) y t i b c past pivot r :=
  ⟨⟨outputSlot N x k h.live.key,outputSlot N x k h.live.mark,h.live.shape⟩,
    outputPage N x k h.page,h.origin,h.full,h.creditBound⟩

def later (x k : Term n) (h : Reserve Δ N s y t i b c past pivot r)
    (creditOk : Proof Δ (Internal.lower r .one)) :
    Return Δ N (output N s x (.unary .succ k)) y t i b c past pivot y := by
  have a := preserve x (.unary .succ k) h
  have e := loopNext (Δ := Δ) N (mid N s x (.unary .succ k)) k
  have g := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))
  have key := (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode e.symmEq))
    (.refl _)).eqTrans a.live.key
  exact a.ready creditOk (changeMem g (liveRefl key))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
