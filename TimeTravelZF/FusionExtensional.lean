import TimeTravelZF.FusionSelection

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

open Source.Schema (prepend selectP relationP)
open Transfer (atMap)
open Program.Schema (sepIndex repIndex)

/-- Each slot is shifted before the outer map reads it. Thus the head of
the outer map is unused, and its tail can be checked pointwise. -/
def EqualSlots (s t : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (x : Term m),
    Proof Γ (.eq (.binary s x .zero) (.binary t x .zero))

def viaLift (s t : Program 2) (eq : EqualSlots s t) : Scheme := by
  refine ⟨liftIndex,prepend 0 s,t,0,0,?_⟩
  intro m Γ x
  have e := (underZero (Δ := Γ) liftIndex x .zero).symmEq.eqTrans (liftBase _)
  exact (underZero _ _ _).eqTrans ((mapTwo (prepend 0 s) e (.refl _)).eqTrans
    ((Align.prependEq 0 s _ _).eqTrans ((succBranch _ _ _).eqTrans
      ((mapTwo s (predSucc x) (.refl _)).eqTrans (eq x)))))

def congruent (s t : Program 2) (eq : EqualSlots s t) {d a : Term n}
    (valid : Proof Δ (fitsAt d a)) : Proof Δ (.eq (atMap s a) (atMap t a)) :=
  (full (viaLift s s (fun _ => .refl _)) rfl valid).symmEq.eqTrans
    (full (viaLift s t eq) rfl valid)

def sepEq (x : Term n) :
    Proof Δ (.eq (.binary sepIndex x .zero)
      (.ternary .ifZero x .zero (.binary .add x (.numeral 2)))) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  exact ternaryComp .ifZero _ (.zero 2) _ xs e (.equation (.zero xs))
    (binaryComp .add _ _ xs e (numeralEquation xs 2))

def splitSlot (s t : Program 2) (x : Term n)
    (z : Proof Δ (.eq (.binary s .zero .zero) (.binary t .zero .zero)))
    (p : ∀ y : Term n, Proof Δ (.eq (.binary s (.unary .succ y) .zero)
      (.binary t (.unary .succ y) .zero))) :
    Proof Δ (.eq (.binary s x .zero) (.binary t x .zero)) := by
  refine Match.byFlag x ?_ ?_
  · have e : Proof (.eq x .zero :: Δ) (.eq x .zero) := assumeEq
    exact (mapTwo s e (.refl _)).eqTrans ((PRA.under _ z).eqTrans (mapTwo t e.symmEq (.refl _)))
  · let y := Term.unary .pred x
    have e : Proof (.eq x (.unary .succ y) :: Δ) (.eq x (.unary .succ y)) := assumeEq
    exact (mapTwo s e (.refl _)).eqTrans ((PRA.under _ (p y)).eqTrans (mapTwo t e.symmEq (.refl _)))

def separationSlots : EqualSlots sepIndex (selectP 0 3) := by
  intro m Γ x
  refine splitSlot _ _ x ((sepEq _).eqTrans ((zeroBranch _ _).eqTrans (head 0 3).symmEq)) ?_
  intro y
  exact (sepEq _).eqTrans ((succBranch _ _ _).eqTrans ((succAdd _ _).eqTrans
    ((addSucc y (.numeral 2)).symmEq.eqTrans (tail 0 3 y).symmEq)))

def repEq (i j r : Nat) (x : Term n) :
    Proof Δ (.eq (.binary (repIndex i j r) x .zero)
      (.ternary .ifZero x (.numeral i)
        (.ternary .ifZero (.unary .pred x) (.numeral j) (.binary .add x (.numeral r))))) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  exact ternaryComp .ifZero _ _ _ xs e (numeralEquation xs i)
    (ternaryComp .ifZero _ _ _ xs (unaryComp .pred _ xs e) (numeralEquation xs j)
      (binaryComp .add _ _ xs e (numeralEquation xs r)))

def repTail (i j r : Nat) (y : Term n) :
    Proof Δ (.eq (.binary (repIndex i j r) (.unary .succ y) .zero)
      (.ternary .ifZero y (.numeral j) (.binary .add y (.numeral (r+1))))) :=
  (repEq _ _ _ _).eqTrans ((succBranch _ _ _).eqTrans
    (mapThree .ifZero (predSucc y) (.refl _) ((succAdd _ _).eqTrans (addSucc y _).symmEq)))

def relTail (i j r : Nat) (y : Term n) :
    Proof Δ (.eq (.binary (relationP i j r) (.unary .succ y) .zero)
      (.binary (selectP j r) y .zero)) :=
  (Align.prependEq i (selectP j r) _ _).eqTrans ((succBranch _ _ _).eqTrans
    (mapTwo (selectP j r) (predSucc y) (.refl _)))

def replacementSlots (i j r : Nat) : EqualSlots (repIndex i j r) (relationP i j (r+2)) := by
  intro m Γ x
  refine splitSlot _ _ x ?_ ?_
  · exact (repEq _ _ _ _).eqTrans ((zeroBranch _ _).eqTrans
      ((Align.prependEq i (selectP j (r+2)) .zero .zero).eqTrans (zeroBranch _ _)).symmEq)
  intro y
  refine (repTail i j r y).eqTrans (Proof.eqTrans ?_ (relTail i j (r+2) y).symmEq)
  refine Match.byFlag y ?_ ?_
  · have e : Proof (.eq y .zero :: Γ) (.eq y .zero) := assumeEq
    exact (mapThree .ifZero e (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
      ((mapTwo (selectP j (r+2)) e (.refl _)).eqTrans (head _ _)).symmEq)
  · let z := Term.unary .pred y
    have e : Proof (.eq y (.unary .succ z) :: Γ) (.eq y (.unary .succ z)) := assumeEq
    exact (mapThree .ifZero e (.refl _) (mapTwo .add e (.refl _))).eqTrans
      ((succBranch _ _ _).eqTrans ((succAdd _ _).eqTrans ((addSucc z (.numeral (r+1))).symmEq.eqTrans
        ((mapTwo (selectP j (r+2)) e (.refl _)).eqTrans (tail _ _ _)).symmEq)))

variable {a d : Term n}

def separation (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (atMap sepIndex a) (atMap (selectP 0 3) a)) :=
  congruent _ _ separationSlots sc

def replacement (i j r : Nat) (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (atMap (repIndex i j r) a) (atMap (relationP i j (r+2)) a)) :=
  congruent _ _ (replacementSlots i j r) sc

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
