import TimeTravelZF.WitnessRow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

variable {m : Nat} {xs : Fin m → Term n} {g : Term n}

def keeps (Δ : List (Formula n)) (xs : Fin m → Term n) (g : Term n) (f : Program m) :=
  Proof Δ (.eq (ctx (.app f xs)) g)

def keepsCell (j : Nat) {v : Program m} (op l r : Program m)
    (h : Proof Δ (.eq (.app v xs) g)) : keeps Δ xs g (cellP j op v l r) :=
  (ctxMap (buildCell j (p := op) (u := l) (v := r) (.refl _) h (.refl _) (.refl _))).eqTrans
    (cellContext _ _ _ _ _)

def keepsBranch (x y : Program m) {a b : Program m}
    (ha : keeps Δ xs g a) (hb : keeps Δ xs g b) : keeps Δ xs g (ifLt x y a b) := by
  let p := sub.apply₂ y x
  let F := Formula.eq (.app p xs) .zero
  have split : Proof Δ (.imp F.neg F.neg) := .impIntro (.logical (.premise .zero))
  unfold keeps
  refine casesOf (P := F) (Q := F.neg) split ?_ ?_
  · exact (ctxMap (takeZero p b a xs assumeEq (.refl _))).eqTrans (PRA.under F hb)
  · have nz : Proof (F.neg :: Δ) F.neg := .logical (.premise .zero)
    exact (ctxMap (takeSucc p b a xs (.impElim (zeroCases _) nz) (.refl _))).eqTrans
      (PRA.under _ ha)

def keepsUnary (op l : Program m) {v : Program m} (h : Proof Δ (.eq (.app v xs) g)) :
    keeps Δ xs g (unaryP op v l) := by
  unfold unaryP
  exact keepsBranch _ _ (keepsCell 1 _ _ _ h)
    (keepsBranch _ _ (keepsCell 3 _ _ _ h)
      (keepsBranch _ _ (keepsCell 1 _ _ _ h)
        (keepsBranch _ _ (keepsCell 3 _ _ _ h)
          (keepsBranch _ _ (keepsCell 1 _ _ _ h) (keepsCell 3 _ _ _ h)))))

def keepsRebuild (shape op l r : Program m) {v : Program m}
    (h : Proof Δ (.eq (.app v xs) g)) : keeps Δ xs g (rebuildP shape op v l r) := by
  unfold rebuildP
  exact keepsBranch _ _ (keepsCell 0 _ _ _ h)
    (keepsBranch _ _ (keepsUnary _ _ h)
      (keepsBranch _ _ (keepsCell 3 _ _ _ h) (keepsCell 3 _ _ _ h)))

/-- Even malformed input, including zero, has the same decoded context
after rebuilding. Only the outermost cell of each branch matters. -/
def lowerContext (x : Term n) : Proof Δ (.eq (ctx (lowered x)) (ctx x)) := by
  let xs := lowerArgs x
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have h : Proof Δ (.eq (.app gammaP xs) (ctx x)) :=
    unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq i))
  exact (ctxMap (lowerOpen x)).eqTrans
    (keepsRebuild shapeP instructionP (readChild .leftCode) (readChild .rightCode) h)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
