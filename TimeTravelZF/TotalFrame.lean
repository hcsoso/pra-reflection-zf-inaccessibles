import TimeTravelZF.TotalBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

def obj (w : Term n) := Term.unary .leftCode (.unary bindings w)
def nums (w : Term n) := Term.unary .rightCode (.unary bindings w)
def packed (kind key data env : Term n) :=
  Term.binary .pairCode kind (.binary .pairCode key (.binary .pairCode data env))

def bindingsEq (w : Term n) : Proof Δ (.eq (.unary bindings w)
    (.unary .rightCode (.unary .rightCode (.unary .rightCode w)))) := by
  let ys : Fin 1 → Term n := Fin.cases w Fin.elim0
  exact unaryComp .rightCode _ ys (unaryComp .rightCode .rightCode ys (.refl _))

def unpack {w kind key data reps numbers : Term n}
    (e : Proof Δ (.eq w (packed kind key data (.binary .pairCode reps numbers)))) :
    Proof Δ (.conj (.eq (obj w) reps) (.eq (nums w) numbers)) := by
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have s := (mapOne .rightCode r).eqTrans (pairFields.right _ _)
  have u := (bindingsEq w).eqTrans ((mapOne .rightCode s).eqTrans (pairFields.right _ _))
  exact .conjIntro ((mapOne .leftCode u).eqTrans (pairFields.left _ _))
    ((mapOne .rightCode u).eqTrans (pairFields.right _ _))

def saved (w v fields : Term n) := Term.ternary TriggerRecord.saveFrame w v fields

def saveEq (w v fields : Term n) :
    Proof Δ (.conj (.eq (obj (saved w v fields)) (push v (obj w)))
      (.eq (nums (saved w v fields)) .zero)) := by
  let ys : Fin 3 → Term n := Fin.cases w (Fin.cases v (Fin.cases fields Fin.elim0))
  have old : Proof Δ (.eq (.app (.proj 0) ys) w) := .equation (.proj 0 ys)
  have val : Proof Δ (.eq (.app (.proj 1) ys) v) := .equation (.proj 1 ys)
  have h : Proof Δ (.eq (.app (.proj 2) ys) fields) := .equation (.proj 2 ys)
  have reps := unaryComp .leftCode _ ys (unaryComp bindings _ ys old)
  have z := numeralEquation (Δ := Δ) ys 0
  exact unpack (binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys h)
    (binaryComp .pairCode _ _ ys (unaryComp .rightCode _ ys h)
      (binaryComp .pairCode _ _ ys z
        (binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys val reps) z))))

def extended (num : Bool) (w v : Term n) := Term.binary (extendFrame num) w v

def extendEq (num : Bool) (w v : Term n) :
    Proof Δ (.conj (.eq (obj (extended num w v)) (if num then obj w else push v (obj w)))
      (.eq (nums (extended num w v)) (if num then push v (nums w) else nums w))) := by
  let ys : Fin 2 → Term n := Fin.cases w (Fin.cases v Fin.elim0)
  have old : Proof Δ (.eq (.app (.proj 0) ys) w) := .equation (.proj 0 ys)
  have val : Proof Δ (.eq (.app (.proj 1) ys) v) := .equation (.proj 1 ys)
  have tail := unaryComp .rightCode _ ys old
  have data := unaryComp .rightCode _ ys tail
  have env := (unaryComp .rightCode _ ys data).eqTrans (bindingsEq w).symmEq
  have a := unaryComp .leftCode _ ys env
  have b := unaryComp .rightCode _ ys env
  have kind := unaryComp .leftCode _ ys old
  have key := unaryComp .leftCode _ ys tail
  have arg := unaryComp .leftCode _ ys data
  cases num
  · exact unpack (binaryComp .pairCode _ _ ys kind (binaryComp .pairCode _ _ ys key
      (binaryComp .pairCode _ _ ys arg
        (binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys val a) b))))
  · exact unpack (binaryComp .pairCode _ _ ys kind (binaryComp .pairCode _ _ ys key
      (binaryComp .pairCode _ _ ys arg
        (binaryComp .pairCode _ _ ys a (binaryComp .nodeCode _ _ ys val b)))))

variable {w v : Term n}

def liveMap (e : Proof Δ (.eq x y)) (h : Proof Δ (live d y)) : Proof Δ (live d x) :=
  replaceBound (.refl _) (mapOne .succ (peakMap e.symmEq)) h

def saveLive (fields : Term n) (ok : Proof Δ (live d (obj w)))
    (h : Proof Δ (Internal.lower d (.unary .succ v))) :
    Proof Δ (live d (obj (saved w v fields))) :=
  liveMap (.conjLeft (saveEq _ _ _)) (extend h ok)

def objectLive (ok : Proof Δ (live d (obj w)))
    (h : Proof Δ (Internal.lower d (.unary .succ v))) :
    Proof Δ (live d (obj (extended false w v))) :=
  liveMap (.conjLeft (extendEq false _ _)) (extend h ok)

def numberLive (v : Term n) (ok : Proof Δ (live d (obj w))) :
    Proof Δ (live d (obj (extended true w v))) :=
  liveMap (.conjLeft (extendEq true _ _)) ok

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
