import TimeTravelZF.RaiseMaps

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Raise
open Script.Scan Rename Program.Schema

variable {s : Program 2} {m : Nat} {x y a b d : Term n}

variable {p r : Program 1} {k : Term n}

def neg (h : Proof Δ (fitsAt d (.unary p a))) :
    Proof Δ (fitsAt d (.unary (negP p) a)) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have e := fixedEq 2 (xs := xs) (p := p) (Δ := Δ) (.refl _)
  exact liveEq (mapTwo scopedZF (.refl _) e.symmEq) (liveEq (negScope _ _).symmEq h)

def both (l : Proof Δ (fitsAt d (.unary p a))) (h : Proof Δ (fitsAt d (.unary r a))) :
    Proof Δ (fitsAt d (.unary (conjP p r) a)) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have e := fixedEq 3 (binaryComp (Δ := Δ) .pairCode p r xs (.refl _) (.refl _))
  exact liveEq (mapTwo scopedZF (.refl _) e.symmEq) (formJoin l h)

def implies (l : Proof Δ (fitsAt d (.unary p a))) (h : Proof Δ (fitsAt d (.unary r a))) :
    Proof Δ (fitsAt d (.unary (impP p r) a)) :=
  neg (both l (neg h))

def equiv (l : Proof Δ (fitsAt d (.unary p a))) (h : Proof Δ (fitsAt d (.unary r a))) :
    Proof Δ (fitsAt d (.unary (iffP p r) a)) :=
  both (implies l h) (implies h l)

def ex (h : Proof Δ (fitsAt (.unary .succ d) (.unary p a))) :
    Proof Δ (fitsAt d (.unary (exP p) a)) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have e := fixedEq 4 (xs := xs) (p := p) (Δ := Δ) (.refl _)
  exact liveEq (mapTwo scopedZF (.refl _) e.symmEq) (formExists h)

def forallP (h : Proof Δ (fitsAt (.unary .succ d) (.unary p a))) :
    Proof Δ (fitsAt d (.unary (allP p) a)) :=
  neg (ex (neg h))

def smallAtom (j : Nat) (lt : j < 2) (i u m : Nat) (hi : i ≤ m) (hu : u ≤ m) (k a : Term n) :
    Proof Δ (fitsAt (.unary .succ (bump k m))
      (.unary (Lowering.fixed j (pairCode.apply₂ (constNat 1 i) (constNat 1 u))) a)) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have eq := fixedEq j (binaryComp (Δ := Δ) .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs u))
  have cover := replaceBound (addBump k m) (.refl _) (pad (Δ := Δ) k m)
  have bound := incBound (incBound (extendBound cover
    (capMax (numeralLe i m hi) (numeralLe u m hu))))
  have e := (mapOne ArityProgram.setArity eq).eqTrans (atomArity j lt _ _)
  exact liveEq (scopeOpen _ _ _ e).symmEq (scopedBy (.succNotZero _) bound)

def separation (h : Proof Δ (fitsAt (Ax.limit 7 k) a)) :
    Proof Δ (fitsAt (.unary .succ k) (.unary Close.sep a)) := by
  have sc := liveEq (mapTwo scopedZF (addBump k 1) (.refl _)) h
  have m := matrixScope sepBound sc
  have u := smallAtom (Δ := Δ) 1 (by decide) 0 1 2 (by decide) (by decide) k a
  have v := smallAtom (Δ := Δ) 1 (by decide) 0 2 2 (by decide) (by decide) k a
  exact ex (forallP (equiv u (both v m)))

def replacement (h : Proof Δ (fitsAt (Ax.limit 8 k) a)) :
    Proof Δ (fitsAt (.unary .succ k) (.unary Close.rep a)) := by
  have sc := liveEq (mapTwo scopedZF (addBump k 2) (.refl _)) h
  have w := matrixScope (repBound 1 0 1 (by decide) (by decide)) sc
  have c := matrixScope (repBound 2 0 2 (by decide) (by decide)) sc
  have o := matrixScope (repBound 0 1 2 (by decide) (by decide)) sc
  have e := smallAtom (Δ := Δ) 0 (by decide) 0 1 3 (by decide) (by decide) k a
  have u := smallAtom (Δ := Δ) 1 (by decide) 0 1 1 (by decide) (by decide) k a
  have v := smallAtom (Δ := Δ) 1 (by decide) 0 1 2 (by decide) (by decide) k a
  have z := smallAtom (Δ := Δ) 1 (by decide) 0 3 3 (by decide) (by decide) k a
  exact implies (forallP (implies u (ex (both w (forallP (implies c e))))))
    (ex (forallP (equiv v (ex (both z o)))))

end TreeScan.Raise
end TimeTravelZF.Aux.Replay.Numeric.Internal
