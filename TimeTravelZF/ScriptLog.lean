import TimeTravelZF.ScriptRun

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script
open ZF.ScriptStack
variable (f : Program 2)

def logged (j s : Term n) := Term.binary (logRun (scriptStep f)) j s
def savedLog (j s : Term n) := Term.unary .rightCode (logged f j s)
def stackAt (j s : Term n) := Term.binary (scriptRun f) j s

def recordTerm (s l : Term n) :=
  let cell := Term.unary .pred s
  Term.ternary .ifZero cell l (.binary .nodeCode (.unary .leftCode (.unary .pred cell)) l)

def logZero (s : Term n) : Proof Δ (.eq (logged f .zero s) (.binary .pairCode s .zero)) := by
  let xs : Fin 1 → Term n := Fin.cases s Fin.elim0
  exact (recBase s (pairCode.apply₂ (.proj 0) (.zero 1))
    ((logStep (scriptStep f)).apply₁ (.proj 1))).eqTrans
    (binaryComp .pairCode (.proj 0) (.zero 1) xs (.equation (.proj 0 xs)) (.equation (.zero xs)))

def logNext (j s : Term n) : Proof Δ (.eq (logged f (.unary .succ j) s)
    (.unary (logStep (scriptStep f)) (logged f j s))) := by
  let xs : Fin 3 → Term n := Fin.cases j (Fin.cases (logged f j s) (Fin.cases s Fin.elim0))
  exact (recStep j s (pairCode.apply₂ (.proj 0) (.zero 1))
    ((logStep (scriptStep f)).apply₁ (.proj 1))).eqTrans
    (unaryComp _ (.proj 1) xs (.equation (.proj 1 xs)))

def openLog (v : Term n) : Proof Δ (.eq (.unary (logStep (scriptStep f)) v)
    (.binary .pairCode (.unary (scriptStep f) (.unary .leftCode v))
      (recordTerm (.unary .leftCode v) (.unary .rightCode v)))) := by
  let xs : Fin 1 → Term n := Fin.cases v Fin.elim0
  have cell : Proof Δ (.eq (.app (pred.apply₁ leftCode) xs) (.unary .pred (.unary .leftCode v))) :=
    unaryComp .pred .leftCode xs (.refl _)
  have head := unaryComp .leftCode _ xs (unaryComp .pred _ xs cell)
  exact binaryComp .pairCode _ _ xs (unaryComp (scriptStep f) .leftCode xs (.refl _))
    (ternaryComp .ifZero _ .rightCode _ xs cell (.refl _)
      (binaryComp .nodeCode _ .rightCode xs head (.refl _)))

def logPair (j s : Term n) : Proof Δ (.eq (logged f (.unary .succ j) s)
    (.binary .pairCode (.unary (scriptStep f) (.unary .leftCode (logged f j s)))
      (recordTerm (.unary .leftCode (logged f j s)) (savedLog f j s)))) :=
  (logNext f _ _).eqTrans (openLog f _)

def logProjection (j s : Term n) :
    Proof Δ (.eq (.unary .leftCode (logged f j s)) (stackAt f j s)) := by
  let a := Term.unary .leftCode (logged f (.var 0) (rise s))
  let b := stackAt f (.var 0) (rise s)
  have h : Proof Δ ((Formula.eq a b).instantiate j) := by
    refine eqInd a b j ?_ ?_
    · simp only [a,b,logged,stackAt,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne .leftCode (logZero f _)).eqTrans
        ((pairFields.left _ _).eqTrans (runZero f _).symmEq)
    · simp only [a,b,logged,stackAt,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne .leftCode (logPair f _ _)).eqTrans ((pairFields.left _ _).eqTrans
        ((mapOne (scriptStep f) assumeEq).eqTrans (runNext f _ _).symmEq))
  simpa only [a,b,logged,stackAt,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using h

def recordCongr {x y : Term n} (e : Proof Δ (.eq x y)) (l : Term n) :
    Proof Δ (.eq (recordTerm x l) (recordTerm y l)) :=
  mapThree .ifZero (mapOne .pred e) (.refl l)
    (mapTwo .nodeCode (mapOne .leftCode (mapOne .pred (mapOne .pred e))) (.refl l))

def savedZero (s : Term n) : Proof Δ (.eq (savedLog f .zero s) .zero) :=
  (mapOne .rightCode (logZero f _)).eqTrans (pairFields.right _ _)

def savedNext (j s : Term n) : Proof Δ (.eq (savedLog f (.unary .succ j) s)
    (recordTerm (stackAt f j s) (savedLog f j s))) :=
  (mapOne .rightCode (logPair f _ _)).eqTrans ((pairFields.right _ _).eqTrans
    (recordCongr (logProjection f j s) _))

def frameTraceEquation (p : Term n) :
    Proof Δ (.eq (.unary frameTrace p) (savedLog rules p (firstState p .zero))) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  have x : Proof Δ (.eq (.app (.proj 0) xs) p) := .equation (.proj 0 xs)
  have a := binaryComp .pairCode _ _ xs x (binaryComp .pairCode _ _ xs z z)
  have b := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs a z)
  exact unaryComp .rightCode _ xs (binaryComp (logRun (scriptStep rules)) _ _ xs x b)

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
