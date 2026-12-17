import TimeTravelZF.CounterLift
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

variable {b g q r u v i j : Term n}

/-- Change the displayed head of a context by an equality proved in
PRA. No checker instruction is consumed. -/
def changeHead (eq : Proof Δ (.eq x y))
    (h : Proof Δ (segment q d (push y g) b t)) :
    Proof Δ (segment q d (push x g) b t) := by
  have ctx := mapTwo .nodeCode eq (.refl g)
  have entry := mapTwo .pairCode (.refl q) (mapTwo .pairCode (.refl d) ctx)
  have state := mapOne .succ (mapTwo .nodeCode entry (.refl b))
  exact .conjIntro (.conjLeft h)
    ((mapTwo (scriptRun rules) (.refl t) state).eqTrans (.conjRight h))

def useAt (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (existsCode x))))
    (fit : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (.binary formulaInstantiate x i) y))
    (sub : Proof Δ (segment q d (push (negCode y) g) b t)) :
    Proof Δ (segment (instCode x i q) d g b (.unary .succ t)) :=
  inst scope mem fit (changeHead (mapTwo .nodeCode (.refl (.numeral 2)) eq) sub)

def useScope (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (existsCode x))))
    (fit : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (.binary formulaInstantiate x i) y)) :
    Proof Δ (inScope d (push (negCode y) g)) :=
  scopeCons (negateFit (liveEq (mapTwo scopedZF (.refl d) eq)
    (Inst.scope (existsScope (strip scope mem)) fit))) scope

def allCode (x : Term n) := negCode (existsCode (negCode x))
def applyAtCode (x i y q : Term n) := instCode (negCode x) i (forceCode y q)

def applyAt (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (allCode x)))
    (fit : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (.binary formulaInstantiate (negCode x) i) (negCode y)))
    (sub : Proof Δ (segment q d (consequent y g) b t)) :
    Proof Δ (segment (applyAtCode x i y q) d g b (.unary .succ (.unary .succ t))) :=
  useAt scope mem fit eq (double (useScope scope mem fit eq) (presentHead _ _) sub)

def applyScope (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (allCode x)))
    (fit : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (.binary formulaInstantiate (negCode x) i) (negCode y))) :
    Proof Δ (inScope d (consequent y g)) := by
  have sc := useScope scope mem fit eq
  exact scopeCons (liveEq (negScope _ _) (strip sc (presentHead _ _))) sc

def retain (y : Term n) (h : Proof Δ (present g x)) :
    Proof Δ (present (consequent y g) x) := presentTail _ (presentTail _ h)

def firstSlot (d : Term n) : Proof Δ (Internal.lower (.unary .succ d) .one) :=
  atLeastOne (.succNotZero d)

def denyCode (x i u v q : Term n) := instCode x i (passCode u v q)

/-- A negative existential with a conjunctive body. A known first
conjunct forces the second negative branch. -/
def deny (scope : Proof Δ (inScope d g)) (mem : Proof Δ (present g (negCode (existsCode x))))
    (fit : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (.binary formulaInstantiate x i) (sourceJoin u v)))
    (yes : Proof Δ (present g u))
    (sub : Proof Δ (segment q d (push (negCode v) (push (negCode (sourceJoin u v)) g)) b t)) :
    Proof Δ (segment (denyCode x i u v q) d g b (.unary .succ (.unary .succ (.unary .succ t)))) :=
  useAt scope mem fit eq
    (pass (useScope scope mem fit eq) (presentHead _ _) (presentTail _ yes) sub)

def closeCode (x i u v : Term n) := denyCode x i u v (push .zero v)

def denyBoth (b : Term n) (scope : Proof Δ (inScope d g))
    (mem : Proof Δ (present g (negCode (existsCode x))))
    (fit : Proof Δ (Internal.lower d (.unary .succ i)))
    (eq : Proof Δ (.eq (.binary formulaInstantiate x i) (sourceJoin u v)))
    (yes : Proof Δ (present g u)) (alsoYes : Proof Δ (present g v)) :
    Proof Δ (segment (closeCode x i u v) d g b (.numeral 4)) :=
  deny scope mem fit eq yes (closeLeft (useScope scope mem fit eq) (presentTail _ alsoYes) b)

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
