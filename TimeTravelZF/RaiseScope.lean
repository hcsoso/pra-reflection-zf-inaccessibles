import TimeTravelZF.CloseFamily

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Raise
open Script.Scan Rename Program.Schema

variable {s : Program 2} {m : Nat} {x y a b d : Term n}

def plus (x : Term n) (m : Nat) := Term.binary .add x (.numeral m)
def widthP (m : Nat) := add.apply₂ (.proj 0 : Program 1) (constNat 1 m)

def widthEq (m : Nat) (x : Term n) : Proof Δ (.eq (.unary (widthP m) x) (plus x m)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact binaryComp .add (.proj 0) _ xs (.equation (.proj 0 xs)) (numeralEquation xs m)

def addRight (m : Nat) (e : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (plus x m) (plus y m)) := by
  let z := Term.binary .sub x y
  exact fitOfGap ((addAssoc y (.numeral m) z).eqTrans
    ((mapTwo .add (.refl y) (addComm _ _)).eqTrans
      ((addAssoc y z _).symmEq.eqTrans (mapTwo .add e (.refl _)))))

def addLeft (a : Term n) (e : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (.binary .add a x) (.binary .add a y)) :=
  fitOfGap ((addAssoc a y (.binary .sub x y)).eqTrans (mapTwo .add (.refl _) e))

def Bound (s : Program 2) (m : Nat) :=
  ∀ {n : Nat} {Γ : List (Formula n)} (x b : Term n),
    Proof Γ (Internal.lower (plus x m) (.binary s x b))

def under (h : Bound s m) (x d b : Term n) :
    Proof Δ (Internal.lower (plus x m) (.ternary (underBinders s) x d b)) := by
  refine casesOf (P := Internal.lower x d) (Q := upper x d) (Internal.compare x d) ?_ ?_
  · have u : Proof (Internal.lower x d :: Δ) (Internal.lower x d) := assumeEq
    have e := (addAssoc d (.binary .sub x d) (.numeral m)).symmEq.eqTrans
      (mapTwo .add u (.refl _))
    exact replaceBound e (freeSlot s b u).symmEq (addLeft d (h _ b))
  · have u : Proof (upper x d :: Δ) (upper x d) := assumeEq
    exact replaceBound (.refl _) (fixedSlot s b u).symmEq (fitOfGap (.refl _))

def atomScope (h : Bound s m) (j : Nat) (lt : j < 2) (x y r k d : Term n)
    (ok : Proof Δ (fitsAt d (joinCode j x y))) :
    Proof Δ (fitsAt (.unary (widthP m) d) (Rename.entry s (joinCode j x y) r k)) := by
  have old := slotBound (d := d) (x := atomWidth x y)
    (liveEq (scopeOpen d _ _ (atomArity j lt x y)) ok)
  have v := maxBounds (Δ := Δ) x y
  have l := extendBound (addRight m (Proof.conjLeft v)) (under h x (depth k r) (.unary .rightCode k))
  have u := extendBound (addRight m (Proof.conjRight v)) (under h y (depth k r) (.unary .rightCode k))
  have bound := addRight m old
  have left := (succAdd (Δ := Δ) d (.numeral m)).eqTrans (mapOne .succ (widthEq m d).symmEq)
  have right := (succAdd (.unary .succ (larger x y)) (.numeral m) (Δ := Δ)).eqTrans
    (mapOne .succ (succAdd _ _))
  have le := extendBound (replaceBound left right bound) (incBound (incBound (capMax l u)))
  have e := (mapOne ArityProgram.setArity (atAtom (Δ := Δ) s j lt x y r k)).eqTrans
    (atomArity j lt _ _)
  exact liveEq (scopeOpen _ _ _ e).symmEq (scopedBy (.succNotZero _) le)

def shift (h : Bound s m) : Lift.Shift where
  indexMap := s
  width := widthP m
  succWidth d := (widthEq m _).eqTrans ((succAdd d _).eqTrans (mapOne .succ (widthEq m d).symmEq))
  atom := atomScope h

def scope (h : Bound s m) (b : Term n) (ok : Proof Δ (fitsAt d a)) :
    Proof Δ (fitsAt (plus d m) (.binary (formulaRename s) a b)) :=
  liveEq (mapTwo scopedZF (widthEq m d) (Rename.launch s a b).symmEq)
    (Lift.preserve (shift h) (Rename.key a b) (withinSelf a) ok)

end TreeScan.Raise
end TimeTravelZF.Aux.Replay.Numeric.Internal
