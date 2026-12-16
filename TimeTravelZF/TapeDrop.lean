import TimeTravelZF.TapeProof

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def dropStep : Program 3 := ifZero.apply₃ (.proj 1) (.zero 3)
  (rightCode.apply₁ (pred.apply₁ (.proj 1)))

def pop (x : Term n) := Term.ternary .ifZero x .zero (.unary headP x)

def popMap {x y : Term n} (h : Proof Δ (.eq x y)) : Proof Δ (.eq (pop x) (pop y)) :=
  mapThree .ifZero h (.refl _) (mapOne headP h)

def popNode (x t : Term n) : Proof Δ (.eq (pop (.binary .nodeCode x t)) t) :=
  (mapThree .ifZero (nodeEq x t) (.refl _) (pairFields.headNode x t)).eqTrans
    (succBranch _ _ _)

def dropZero (t : Term n) : Proof Δ (.eq (.binary Lists.drop .zero t) t) := by
  let xs : Fin 1 → Term n := Fin.cases t Fin.elim0
  exact (recBase t (.proj 0) dropStep).eqTrans (.equation (.proj 0 xs))

def dropNext (i t : Term n) : Proof Δ (.eq (.binary Lists.drop (.unary .succ i) t)
    (pop (.binary Lists.drop i t))) := by
  let v := Term.binary Lists.drop i t
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases v (Fin.cases t Fin.elim0))
  have h : Proof Δ (.eq (.app (.proj 1) xs) v) := .equation (.proj 1 xs)
  have p := unaryComp .pred _ xs h
  have q := unaryComp .rightCode _ xs p
  let ys : Fin 1 → Term n := Fin.cases v Fin.elim0
  have u : Proof Δ (.eq (.unary headP v) (.unary .rightCode (.unary .pred v))) :=
    unaryComp .rightCode .pred ys (.refl _)
  exact (recStep i t (.proj 0) dropStep).eqTrans
    (ternaryComp .ifZero _ (.zero 3) _ xs h (.equation (.zero xs)) (q.eqTrans u.symmEq))

def dropCons (i x t : Term n) : Proof Δ (.eq (.binary Lists.drop (.unary .succ i) (.binary .nodeCode x t)) (.binary Lists.drop i t)) := by
  let l : Term (n+1) := (.binary Lists.drop (.unary .succ (.var 0)) (.binary .nodeCode (rise x) (rise t)))
  let r : Term (n+1) := (.binary Lists.drop (.var 0) (rise t))
  have h : Proof Δ ((Formula.eq l r).instantiate i) := by
    refine eqInd l r i ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (dropNext _ _).eqTrans ((popMap (dropZero _)).eqTrans
        ((popNode _ _).eqTrans (dropZero _).symmEq))
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (dropNext _ _).eqTrans ((popMap assumeEq).eqTrans (dropNext _ _).symmEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero] using h

def lookupAt (t i : Term n) :=
  let v := Term.binary Lists.drop i t
  Term.ternary .ifZero v .zero (.binary .add (.unary tailP v) .one)

def lookupOpen (t i : Term n) :
    Proof Δ (.eq (.binary Lists.lookup t i) (lookupAt t i)) := by
  let xs : Fin 2 → Term n := Fin.cases t (Fin.cases i Fin.elim0)
  have h := binaryComp (Δ := Δ) Lists.drop (.proj 1) (.proj 0) xs
    (.equation (.proj 1 xs)) (.equation (.proj 0 xs))
  let ys : Fin 1 → Term n := Fin.cases (.binary Lists.drop i t) Fin.elim0
  have u : Proof Δ (.eq (.unary tailP (.binary Lists.drop i t))
      (.unary .leftCode (.unary .pred (.binary Lists.drop i t)))) :=
    unaryComp .leftCode .pred ys (.refl _)
  have l := (unaryComp .leftCode _ xs (unaryComp .pred _ xs h)).eqTrans u.symmEq
  exact ternaryComp .ifZero _ _ _ xs h (numeralEquation xs 0)
    (binaryComp .add _ _ xs l (numeralEquation xs 1))

def lookupSame {x y i j : Term n}
    (h : Proof Δ (.eq (.binary Lists.drop i x) (.binary Lists.drop j y))) :
    Proof Δ (.eq (.binary Lists.lookup x i) (.binary Lists.lookup y j)) :=
  (lookupOpen x i).eqTrans ((mapThree .ifZero h (.refl _)
    (mapTwo .add (mapOne tailP h) (.refl _))).eqTrans (lookupOpen y j).symmEq)

def lookupFirst (x t : Term n) : Proof Δ (.eq (.binary Lists.lookup (.binary .nodeCode x t) .zero)
    (.unary .succ x)) := by
  have h := dropZero (Δ := Δ) (.binary .nodeCode x t)
  have hx := (mapOne tailP h).eqTrans (pairFields.tailNode _ _)
  have s := (mapTwo .add hx (.refl (.one : Term n))).eqTrans
    ((addSucc x .zero).eqTrans (mapOne .succ (addZero _)))
  exact (lookupOpen _ _).eqTrans ((mapThree .ifZero (h.eqTrans (nodeEq _ _)) (.refl _) s).eqTrans
    (succBranch _ _ _))

def readAt (t i : Term n) := Term.unary .pred (.binary Lists.lookup t
  (.unary .pred (.binary .sub (.unary Lists.size t) i)))

def readMoveOpen (t i : Term n) : Proof Δ (.eq (.binary Batch.readMove t i) (readAt t i)) := by
  let xs : Fin 2 → Term n := Fin.cases t (Fin.cases i Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) xs) t) := .equation (.proj 0 xs)
  have subEq := binaryComp .sub _ (.proj 1) xs (unaryComp Lists.size _ xs h) (.equation (.proj 1 xs))
  exact unaryComp .pred _ xs (binaryComp Lists.lookup _ _ xs h (unaryComp .pred _ xs subEq))

def readLast (x t : Term n) :
    Proof Δ (.eq (.binary Batch.readMove (.binary .nodeCode x t) (.unary Lists.size t)) x) := by
  let s := Term.unary Lists.size t
  have k := (mapTwo .sub (sizeCons (Δ := Δ) x t) (.refl s)).eqTrans
    ((mapTwo .sub ((zeroAdd (.unary .succ s)).symmEq.eqTrans
      (addSucc .zero s)) (.refl s)).eqTrans
        ((mapTwo .sub (succAdd .zero s).symmEq (.refl s)).eqTrans (cancelAdd _ _)))
  have pos := (mapOne .pred k).eqTrans (predSucc _)
  exact (readMoveOpen _ _).eqTrans ((mapOne .pred ((mapTwo Lists.lookup (.refl _) pos).eqTrans
    (lookupFirst _ _))).eqTrans (predSucc _))

end TimeTravelZF.Aux.Replay.Numeric.Internal
