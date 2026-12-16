import TimeTravelZF.RenameLogical

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename

def depth (k r : Term n) := Term.binary .sub (.unary .leftCode k) r
def act (s : Program 2) (k r i : Term n) :=
  Term.ternary (underBinders s) i (depth k r) (.unary .rightCode k)
def env : Program 3 := .proj 2
def depthP := sub.apply₂ (leftCode.apply₁ env) remaining
def actP (s : Program 2) (v : Program 3) := (underBinders s).apply₃ v depthP (rightCode.apply₁ env)

def actEq {s : Program 2} {a r k i : Term n} {p : Program 3}
    (h : Proof Δ (.eq (.app p (args s a r k)) i)) :
    Proof Δ (.eq (.app (actP s p) (args s a r k)) (act s k r i)) := by
  let xs := args s a r k
  have b : Proof Δ (.eq (.app env xs) k) := .equation (.proj 2 xs)
  exact ternaryComp (underBinders s) _ _ _ xs h
    (binaryComp .sub _ _ xs (unaryComp .leftCode _ xs b) (allowance s _ _ _))
    (unaryComp .rightCode _ xs b)

def chooseAtom (j : Nat) (lt : j < 2) {q : Nat} {xs : Fin q → Term n} {u a : Program q}
    (b : Program q) {v : Term n} (t : Proof Δ (.eq (.app u xs) (.numeral j)))
    (out : Proof Δ (.eq (.app a xs) v)) :
    Proof Δ (.eq (.app (ifLt u (constNat q 2) a b) xs) v) := by
  match j with
  | 0 =>
    have pos := (binaryComp .sub _ _ xs (numeralEquation xs 2) t).eqTrans (subZero _)
    exact takeSucc _ _ _ xs (i := .one) pos out
  | 1 => exact takeLt 1 _ t out
  | j+2 => exact False.elim (by omega)

def atAtom (s : Program 2) (j : Nat) (lt : j < 2) (x y r k : Term n) :
    Proof Δ (.eq (entry s (joinCode j x y) r k)
      (joinCode j (act s k r x) (act s k r y))) := by
  let xs := args s (joinCode j x y) r k
  have t := top (Δ := Δ) s j (.binary .pairCode x y) r k
  have p := payload (Δ := Δ) s j (.binary .pairCode x y) r k
  have l := actEq ((unaryComp .leftCode _ xs p).eqTrans (pairFields.left x y))
  have u := actEq ((unaryComp .rightCode _ xs p).eqTrans (pairFields.right x y))
  have out := binaryComp .pairCode _ _ xs l u
  refine (courseEquation (Renaming.step s) (key (joinCode j x y) r) k).eqTrans ?_
  unfold Renaming.step
  exact binaryComp .nodeCode _ _ xs t (chooseAtom j lt _ t out)

def underEq (s : Program 2) (i d b : Term n) :
    Proof Δ (.eq (.ternary (underBinders s) i d b)
      (.ternary .ifZero (.binary .sub d i) (.binary .add d (.binary s (.binary .sub i d) b)) i)) := by
  let xs := input i d b
  have x : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have y : Proof Δ (.eq (.app (.proj 1) xs) d) := .equation (.proj 1 xs)
  have z : Proof Δ (.eq (.app (.proj 2) xs) b) := .equation (.proj 2 xs)
  exact ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs y x)
    (binaryComp .add _ _ xs y (binaryComp s _ _ xs (binaryComp .sub _ _ xs x y) z)) x

def fixedSlot (s : Program 2) {i d : Term n} (b : Term n) (h : Proof Δ (upper i d)) :
    Proof Δ (.eq (.ternary (underBinders s) i d b) i) := by
  have e := (mapTwo .sub h.symmEq (.refl i)).eqTrans (cancelFirst _ _)
  exact (underEq s i d b).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans
    (succBranch _ _ _))

def freeSlot (s : Program 2) {i d : Term n} (b : Term n) (h : Proof Δ (Internal.lower i d)) :
    Proof Δ (.eq (.ternary (underBinders s) i d b) (.binary .add d (.binary s (.binary .sub i d) b))) := by
  have e := (mapTwo .sub (.refl d) h.symmEq).eqTrans (subBound _ _)
  exact (underEq s i d b).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def shiftFree {i d : Term n} (b : Term n) (h : Proof Δ (Internal.lower i d)) :
    Proof Δ (.eq (.ternary (underBinders liftIndex) i d b) (.unary .succ i)) := by
  let xs : Fin 2 → Term n := Fin.cases (.binary .sub i d) (Fin.cases b Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (.binary .sub i d)) := .equation (.proj 0 xs)
  exact (freeSlot liftIndex b h).eqTrans ((mapTwo .add (.refl d)
    (unaryComp .succ _ xs x)).eqTrans ((addSucc _ _).eqTrans (mapOne .succ h)))

def shiftBound (k r i : Term n) :
    Proof Δ (Internal.lower (.unary .succ i) (act liftIndex k r i)) := by
  let d := depth k r
  refine casesOf (P := Internal.lower i d) (Q := upper i d) (Internal.compare i d) ?_ ?_
  · exact fitOfGap ((addZero _).eqTrans (shiftFree (i := i) (d := d) (.unary .rightCode k) assumeEq))
  · have e := fixedSlot (Δ := upper i d :: Δ) liftIndex (i := i) (d := d) (.unary .rightCode k) assumeEq
    exact fitOfGap ((mapTwo .add e (.refl .one)).eqTrans
      ((addSucc i .zero).eqTrans (mapOne .succ (addZero i))))

end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
