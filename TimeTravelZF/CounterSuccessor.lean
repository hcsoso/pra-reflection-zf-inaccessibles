import TimeTravelZF.CounterUse
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}


namespace Successor

/-- Inputs to the script after the first witness has been exposed.
The old numeral is at slot zero. The new witness will take slot zero
and move the old one to slot one. -/
structure Data (n : Nat) where
  oldMem : Term n
  oldNum : Term n
  stepBody : Term n
  newMem : Term n
  succRel : Term n
  deniedBody : Term n
  numBody : Term n

namespace Data
variable (c : Data n)

def next := block c.newMem c.succRel
def implication := conditional c.oldMem c.next
def moved := Term.unary formulaLift c.oldNum
def close := closeCode c.numBody .one c.moved c.succRel
def reject := denyCode c.deniedBody .zero c.newMem (existsCode c.numBody) c.close
def create := openCode c.newMem c.succRel c.reject
def choose := applyAtCode c.stepBody .zero c.implication
  (applyCode c.oldMem c.next c.create)
def code := openCode c.oldMem c.oldNum c.choose

structure Equations (Δ : List (Formula n)) where
  step : Proof Δ (.eq (.binary formulaInstantiate (negCode c.stepBody) .zero)
    (negCode c.implication))
  member : Proof Δ (.eq (.binary formulaInstantiate c.deniedBody .zero)
    (sourceJoin c.newMem (existsCode c.numBody)))
  numeral : Proof Δ (.eq (.binary formulaInstantiate c.numBody .one)
    (sourceJoin c.moved c.succRel))

variable {g b : Term n}

/-- Both witnesses now exist. The first rejection uses membership of
the new witness. The second uses the old numeral and the successor graph. -/
def rejectRun (e : c.Equations Δ) (b : Term n)
    (scope : Proof Δ (inScope (.unary .succ (.unary .succ d)) g))
    (no : Proof Δ (present g (negCode (existsCode c.deniedBody))))
    (yes : Proof Δ (present g c.newMem))
    (old : Proof Δ (present g c.moved)) (rel : Proof Δ (present g c.succRel)) :
    Proof Δ (segment c.reject (.unary .succ (.unary .succ d)) g b (.numeral 7)) := by
  have fit := firstSlot (Δ := Δ) (.unary .succ d)
  have sc := useScope scope no fit e.member
  have inner := passScope sc (presentHead _ _)
  refine deny scope no fit e.member yes ?_
  exact denyBoth b inner (presentHead _ _) (incBound (firstSlot d)) e.numeral
    (presentTail _ (presentTail _ old)) (presentTail _ (presentTail _ rel))

def createRun (e : c.Equations Δ) (b : Term n)
    (scope : Proof Δ (inScope (.unary .succ d) g))
    (yes : Proof Δ (present g c.next)) (old : Proof Δ (present g c.oldNum))
    (no : Proof Δ (present (lifted g) (negCode (existsCode c.deniedBody)))) :
    Proof Δ (segment c.create (.unary .succ d) g b (.numeral 9)) := by
  refine openBlock scope yes ?_
  exact c.rejectRun e b (insideScope scope yes)
    (presentTail _ (presentTail _ (presentTail _ no)))
    (presentHead _ _) (keepInside _ _ old (.refl _)) (presentTail _ (presentHead _ _))

def afterImp (g : Term n) := consequent c.next (consequent c.implication g)

def chooseRun (e : c.Equations Δ) (b : Term n)
    (scope : Proof Δ (inScope (.unary .succ d) g))
    (step : Proof Δ (present g (allCode c.stepBody)))
    (yes : Proof Δ (present g c.oldMem)) (old : Proof Δ (present g c.oldNum))
    (no : Proof Δ (present (lifted (c.afterImp g)) (negCode (existsCode c.deniedBody)))) :
    Proof Δ (segment c.choose (.unary .succ d) g b (.numeral 14)) := by
  have fit := firstSlot (Δ := Δ) d
  have sc := applyScope scope step fit e.step
  have sc' := consequentScope sc (x := c.oldMem) (y := c.next) (presentHead _ _)
  refine applyAt scope step fit e.step ?_
  refine applyImp sc (presentHead _ _) (retain _ yes) ?_
  exact c.createRun e b sc' (presentHead _ _) (retain _ (retain _ old)) no

/-- Exactly sixteen steps regardless of the numeral, surrounding
context and suspended right branch. -/
def run (e : c.Equations Δ) (b : Term n)
    (scope : Proof Δ (inScope d g))
    (existsOld : Proof Δ (present g (block c.oldMem c.oldNum)))
    (step : Proof Δ (present g x))
    (shift : Proof Δ (.eq (.unary formulaLift x) (allCode c.stepBody)))
    (no : Proof Δ (present g y))
    (shiftTwice : Proof Δ (.eq (.unary formulaLift (.unary formulaLift y))
      (negCode (existsCode c.deniedBody)))) :
    Proof Δ (segment c.code d g b (.numeral 16)) := by
  have sc := insideScope scope existsOld
  have m := keepInside c.oldMem c.oldNum no (.refl _)
  have r := liftPresent (retain c.next (retain c.implication m))
  exact openBlock scope existsOld (c.chooseRun e b sc (keepInside _ _ step shift)
    (presentHead _ _) (presentTail _ (presentHead _ _)) (memTransport (.refl _) shiftTwice.symmEq r))

end Data
end Successor

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
