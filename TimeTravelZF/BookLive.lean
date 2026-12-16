import TimeTravelZF.BookScan

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
variable {m : Nat} {xs : Fin m → Term n}

def alive (Δ : List (Formula n)) (xs : Fin m → Term n) (f : Program m) :=
  Proof Δ (nonzeroTerm (.app f xs))

def aliveCell (j : Nat) (op v l r : Program m) : alive Δ xs (cellP j op v l r) :=
  liveEq (buildCell j (p := op) (q := v) (u := l) (v := r)
    (.refl _) (.refl _) (.refl _) (.refl _)).symmEq
    (liveEq (nodeEq _ _).symmEq (.succNotZero _))

def aliveBranch (x y : Program m) {a b : Program m}
    (ha : alive Δ xs a) (hb : alive Δ xs b) : alive Δ xs (ifLt x y a b) := by
  let p := sub.apply₂ y x
  let F := Formula.eq (.app p xs) .zero
  have split : Proof Δ (.imp F.neg F.neg) := .impIntro (.logical (.premise .zero))
  unfold alive
  refine casesOf (P := F) (Q := F.neg) split ?_ ?_
  · exact liveEq (takeZero p b a xs assumeEq (.refl _)).symmEq (PRA.under F hb)
  · have nz : Proof (F.neg :: Δ) F.neg := .logical (.premise .zero)
    exact liveEq (takeSucc p b a xs (.impElim (zeroCases _) nz) (.refl _)).symmEq
      (PRA.under _ ha)

def aliveUnary (op v l : Program m) :
    alive Δ xs (unaryP op v l) := by
  unfold unaryP
  exact aliveBranch _ _ (aliveCell 1 _ v _ _)
    (aliveBranch _ _ (aliveCell 3 _ v _ _)
      (aliveBranch _ _ (aliveCell 1 _ v _ _)
        (aliveBranch _ _ (aliveCell 3 _ v _ _)
          (aliveBranch _ _ (aliveCell 1 _ v _ _) (aliveCell 3 _ v _ _)))))

def aliveRebuild (shape op v l r : Program m) : alive Δ xs (rebuildP shape op v l r) := by
  unfold rebuildP
  exact aliveBranch _ _ (aliveCell 0 _ v _ _)
    (aliveBranch _ _ (aliveUnary _ v _)
      (aliveBranch _ _ (aliveCell 3 _ v _ _) (aliveCell 3 _ v _ _)))

def lowerLive (x : Term n) : Proof Δ (nonzeroTerm (lowered x)) :=
  liveEq (lowerOpen x).symmEq
    (aliveRebuild shapeP instructionP gammaP (readChild .leftCode) (readChild .rightCode))
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
