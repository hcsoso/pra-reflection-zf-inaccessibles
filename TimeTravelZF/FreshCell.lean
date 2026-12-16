import TimeTravelZF.LowerContext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fresh
open Lowering Script.Scan

def bank : Term n := tagTerm 4 .zero
def banks : Term n := tagTerm 10 bank

def fixedBanks : Proof Δ (.eq (.unary Commute.targetLift banks) banks) := by
  let xs : Fin 1 → Term n := Fin.cases banks Fin.elim0
  let k : Term n := Rename.key banks .zero
  have h := (binaryComp (Δ := Δ) (Commute.targetRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).eqTrans (Commute.launch _ _ _)
  have room := Rename.initial (Δ := Δ) (banks : Term n) .zero
  have e := room.deeper (bodySmaller (.numeral 10) bank)
  have z := (mapThree (underBinders liftIndex) (.refl .zero) e (.refl (.unary .rightCode k))).eqTrans
    (Rename.boundZero liftIndex _ _)
  have b := (Rename.Target.atBank liftIndex .zero (.unary .pred banks) k).eqTrans
    (mapTwo .nodeCode (.refl _) z)
  exact h.eqTrans ((Rename.Target.atExists liftIndex bank banks k room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) b))

def extension (u : Term n) := push bank (push banks u)
def keep (u l : Term n) := unaryCell 1 u (extension u) l
def witness (g u l : Term n) := unaryCell 6 bank (push banks g) (keep u l)
def leaf (g : Term n) := Stock.cellTerm .zero (tagTerm 21 .zero) (deniedCtx banks g) .zero .zero
def tree (g u l : Term n) := cutCell banks g (witness g u l) (leaf g)

def build (g l : Term n) :
    Proof Δ (.eq (.binary Source.freshCell g l) (tree g (ctx l) l)) := by
  let xs : Fin 2 → Term n := Fin.cases g (Fin.cases l Fin.elim0)
  have f : Proof Δ (.eq (.app (.proj 0) xs) g) := .equation (.proj 0 xs)
  have c : Proof Δ (.eq (.app (.proj 1) xs) l) := .equation (.proj 1 xs)
  have z := numeralEquation (Δ := Δ) xs 0
  have b := fixedEq 4 z
  have e := fixedEq 10 b
  have u := unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq c))
  have k := buildCell 1 (fixedEq 1 u)
    (binaryComp .nodeCode _ _ xs b (binaryComp .nodeCode _ _ xs e u)) c z
  have w := buildCell 1 (fixedEq 6 b) (binaryComp .nodeCode _ _ xs e f) k z
  have r := buildCell 0 (fixedEq 21 z) (binaryComp .nodeCode _ _ xs (fixedEq 8 e) f) z z
  exact buildCell 3 (fixedEq 2 e) f w r

def keepEq {u v l r : Term n} (a : Proof Δ (.eq u v)) (b : Proof Δ (.eq l r)) :
    Proof Δ (.eq (keep u l) (keep v r)) :=
  mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) a)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) a)))) (mapTwo .pairCode b (.refl _))

def lowerFresh {g l u : Term n} (h : Proof Δ (.eq (ctx (lowered l)) u)) :
    Proof Δ (.eq (lowered (.binary Source.freshCell g l)) (tree g u (lowered l))) := by
  have a := (lowerContext l (Δ := Δ)).symmEq.eqTrans h
  have k := (lowerPass 1 (by decide) (ctx l) (extension (ctx l)) l).eqTrans (keepEq a (.refl _))
  have w := (lowerWitness bank (push banks g) (keep (ctx l) l)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode k (.refl _)))
  have r := lowerLeaf (Δ := Δ) (tagTerm 21 .zero) (deniedCtx banks g)
  exact (mapOne lowerCode (build g l)).eqTrans
    ((lowerCut banks g (witness g (ctx l) l) (leaf g)).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode w r)))

end TreeScan.Fresh
end TimeTravelZF.Aux.Replay.Numeric.Internal
