import TimeTravelZF.BoundaryPositiveMark
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

def moves (k : Nat) := Machine.advance k (Machine.travelCode k)
def resultAt (k : Nat) (N t : Term n) := state (Machine.init k) (moves k) N t
def addMove (k : Nat) (t : Term n) (act : Action) (a : Term n) :=
  Term.binary (game k).snoc t (cell act.tag a)

def transition (k : Nat) (act : Action) :=
  act.pick (Machine.drawCode k) (Machine.descendCode k) (Machine.travelCode k)

def advance (act : Action) (prev : Proof Δ (.eq (resultAt k N t) (.unary .succ s)))
    (ok : Proof Δ (.eq (.ternary (transition k act) N s a) (.unary .succ u))) :
    Proof Δ (.eq (resultAt k N (addMove k t act a)) (.unary .succ u)) := by
  have e := (mapTwo (Machine.replay (Machine.init k) (moves k))
    (snocEq (Δ := Δ) t (cell act.tag a)) (.refl N)).eqTrans
      (Deduction.push (Machine.init k) (moves k) N _ _)
  have step := act.step (Δ := Δ) (Machine.drawCode k) (Machine.descendCode k)
    (Machine.travelCode k) N (.unary .succ s) a (.succNotZero _)
  exact e.eqTrans ((mapThree (moves k) (.refl _) prev (.refl _)).eqTrans
    (step.eqTrans ((mapThree (transition k act) (.refl _) (predSucc _) (.refl _)).eqTrans ok)))

def legal (h : Proof Δ (.eq (resultAt k N t) (.unary .succ s))) :
    Proof Δ (.eq (.binary (game k).legal N t) .one) :=
  Deduction.accept (Machine.init k) (moves k) (liveEq h.symmEq (.succNotZero _))

def tape (k : Nat) (i : Term n) := addMove k .zero .draw (batch i)
def opened (k : Nat) (N i : Term n) := pair (pages k N i) (second k N i)

def openingResult (N : Term n) (hi : Proof Δ (Internal.lower (.numeral k) i)) :
    Proof Δ (.eq (resultAt k (.unary .succ N) (tape k i)) (.unary .succ (opened k N i))) :=
  advance .draw (Deduction.empty (Machine.init k) (moves k) N) (openPair N hi)

def initialFacts (k : Nat) (N i : Term n) :=
  Formula.conj (.eq (.binary (game k).legal (.unary .succ N) (tape k i)) .one)
    (.conj (.eq (resultAt k (.unary .succ N) (tape k i)) (.unary .succ (opened k N i)))
      (.conj (.eq (width k (second k N i)) (.numeral (k+2)))
        (mem (companions (second k N i)) (pair (.numeral k) (.numeral (k+1))))))

def starting (N : Term n) (hi : Proof Δ (Internal.lower (.numeral k) i)) :
    Proof Δ (initialFacts k N i) := by
  have h := openingResult N hi
  exact .conjIntro (legal h) (.conjIntro h (.conjIntro (secondWidth _ _ _) (openingMark _ _ _)))

def openingInPRA (k : Nat) : Proof (n := 0) [] (.all (.all (.imp
    (Internal.lower (.numeral k) (.var 0)) (initialFacts k (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.impIntro (starting _ assumeEq)))

def boundariesInPRA (k : Nat) : Proof (n := 0) [] (.all (.all (.imp
    (slotBound k (.var 0)) (.conj (.eq (.binary (Machine.roof k) (second k (.var 1) .zero) (.var 0)) .one)
      (mem (down (second k (.var 1) .zero)) (pair (.numeral (k+1)) (.var 0))))))) :=
  .allIntro (.allIntro (.impIntro (.conjIntro (roofAt _ assumeEq)
    (secondBelow _ _ assumeEq (fitOfGap (zeroAdd _))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent
