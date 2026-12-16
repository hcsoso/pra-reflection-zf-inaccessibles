import TimeTravelZF.TableArithmetic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def mapThree (f : Program 3) {x y a b u v : Term n}
    (h : Proof Δ (.eq x y)) (g : Proof Δ (.eq a b)) (k : Proof Δ (.eq u v)) :
    Proof Δ (.eq (.ternary f x a u) (.ternary f y b v)) := by
  refine Proof.replaceArgs (f := f)
    (xs := Fin.cases x (Fin.cases a (Fin.cases u Fin.elim0)))
    (ys := Fin.cases y (Fin.cases b (Fin.cases v Fin.elim0))) (.refl _) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) j
  · exact h
  · exact g
  · exact k

def pairOpen (x y : Term n) :
    Proof Δ (.eq (.binary .pairCode x y)
      (.ternary .ifZero (.binary .sub y x)
        (.binary .add (.binary .add (.binary .mul x x) x) y)
        (.binary .add (.binary .mul y y) x))) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  let a : Program 2 := .proj 0
  let b : Program 2 := .proj 1
  have hx : Proof Δ (.eq (.app a xs) x) := .equation (.proj 0 xs)
  have hy : Proof Δ (.eq (.app b xs) y) := .equation (.proj 1 xs)
  exact ternaryComp .ifZero _ _ _ xs (binaryComp .sub b a xs hy hx)
    (binaryComp .add _ b xs (binaryComp .add _ a xs (binaryComp .mul a a xs hx hx) hx) hy)
    (binaryComp .add _ a xs (binaryComp .mul b b xs hy hy) hx)

def gap (x y : Term n) :=
  Term.ternary .ifZero (.binary .sub y x) (.binary .add (.binary .mul x x) y) (.binary .mul y y)

def nodeGap (x y : Term n) : Proof Δ (.eq (.binary .nodeCode x y)
    (.binary .add (gap x y) (.unary .succ x))) := by
  let s := Term.binary .mul x x
  have swap : Proof Δ (.eq (.binary .add (.binary .add s x) y)
      (.binary .add (.binary .add s y) x)) :=
    (addAssoc s x y).eqTrans ((mapTwo .add (.refl _) (addComm x y)).eqTrans
      (addAssoc s y x).symmEq)
  exact (nodeEq x y).eqTrans ((mapOne .succ ((pairOpen x y).eqTrans
    ((mapThree .ifZero (.refl _) swap (.refl _)).eqTrans (selectAdd _ _ _ _)))).eqTrans
    (addSucc _ _).symmEq)

def recoverIndex (x y : Term n) :
    let i := Term.binary .nodeCode x y
    Proof Δ (.eq (.binary .sub i (.binary .sub i (.unary .succ x))) (.unary .succ x)) := by
  have e := nodeGap (Δ := Δ) x y
  have dist := (mapTwo .sub e (.refl (.unary .succ x))).eqTrans (cancelAdd _ _)
  exact (mapTwo .sub (e.eqTrans (addComm _ _)) dist).eqTrans (cancelAdd _ _)

def readOpen (i t j : Term n) :
    Proof Δ (.eq (.ternary .readTable i t j)
      (.unary headP (.binary (walk tailP) (.binary .sub i (.unary .succ j)) t))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases t (Fin.cases j Fin.elim0))
  exact unaryComp headP _ xs (binaryComp (walk tailP) _ (.proj 1) xs
    (binaryComp .sub (.proj 0) _ xs (.equation (.proj 0 xs))
      (unaryComp .succ (.proj 2) xs (.equation (.proj 2 xs)))) (.equation (.proj 1 xs)))

def Fields.readParent (c : Fields) (f : Program 3) (x y p : Term n) :
    let i := Term.binary .nodeCode x y
    Proof Δ (.eq (.ternary .readTable i (.binary (paramTable f) i p) x)
      (.binary (paramCourse f) x p)) := by
  let i := Term.binary .nodeCode x y
  have t := (c.backTable (Δ := Δ) f i (.binary .sub i (.unary .succ x)) p).eqTrans
    ((mapTwo (paramTable f) (recoverIndex x y) (.refl p)).eqTrans (tableSucc f x p))
  exact (readOpen _ _ _).eqTrans ((mapOne headP t).eqTrans (c.headNode _ _))

end TimeTravelZF.Aux.Replay.Numeric.Internal
