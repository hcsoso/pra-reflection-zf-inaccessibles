import TimeTravelZF.BranchStacks

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

/-- A successful checker branch exposes exactly k children. Removing
their matching entries recovers the previously checked suffix. -/
def Restores (q : Program 2) (k : Nat) (test : Program 3) (f t a b : Term n)
    (Γ : List (Formula n)) :=
  Proof Γ (nonzeroTerm (.binary q f t)) →
  Proof Γ (inputOK test (.binary q f t) a b) →
  Proof Γ (checked (guarded test) t (below k a) (below k b))

variable {q u v : Program 2} {k : Nat} {test : Program 3} {f t a b : Term n}

def passRight (r : Restores v k test f t a b Δ) :
    Restores (ifZero.apply₃ q (.zero 2) v) k test f t a b Δ := by
  intro live ok
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  have e := ternaryComp (Δ := Δ) .ifZero q (.zero 2) v xs (.refl _) (.equation (.zero xs)) (.refl _)
  have eq := e.eqTrans (passLive (needLive (liveEq e live)))
  exact r (liveEq eq live) ((mapThree (check (guarded test)) eq.symmEq (.refl a) (.refl b)).eqTrans ok)

def passLeft (r : Restores u k test f t a b Δ) :
    Restores (ifZero.apply₃ q u (.zero 2)) k test f t a b Δ := by
  intro live ok
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  have e := ternaryComp (Δ := Δ) .ifZero q u (.zero 2) xs (.refl _) (.refl _) (.equation (.zero xs))
  have z := needZero (liveEq e live)
  have eq := e.eqTrans ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
  exact r (liveEq eq live) ((mapThree (check (guarded test)) eq.symmEq (.refl a) (.refl b)).eqTrans ok)

def Suffix (q : Program 2) (k : Nat) (test : Program 3) (f t a b : Term n)
    (Γ : List (Formula n)) :=
  Proof Γ (checked (guarded test) (.binary q f t) a b) →
  Proof Γ (checked (guarded test) t (below k a) (below k b))

def endSuffix : Suffix (.proj 1) 0 test f t a b Δ := by
  intro h
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  have e : Proof Δ (.eq (.binary (.proj 1) f t) t) := .equation (.proj 1 xs)
  exact (mapThree (check (guarded test)) (mapOne .succ e.symmEq) (.refl a) (.refl b)).eqTrans h

def childSuffix (r : Suffix v k test f t (tl a) (tl b) Δ) :
    Suffix (nodeCode.apply₂ u v) (k+1) test f t a b Δ := by
  intro h
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  have e := binaryComp (Δ := Δ) .nodeCode u v xs (.refl _) (.refl _)
  have row := (mapThree (check (guarded test)) (mapOne .succ e.symmEq) (.refl a) (.refl b)).eqTrans h
  exact r (pop (guarded test) row).rest

def finishSuffix (r : Suffix q k test f t a b Δ) :
    Restores (succ.apply₁ q) k test f t a b Δ := by
  intro _ ok
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases t Fin.elim0)
  have e := unaryComp (Δ := Δ) .succ q xs (.refl _)
  exact r ((mapThree (check (guarded test)) e.symmEq (.refl a) (.refl b)).eqTrans ok)

def checkerPops (j : Nat) (lt : j < 11) (test : Program 3) (f t a b : Term n) :
    Restores (checkerBranches j) (premiseCount j) test f t a b Δ := by
  match j with
  | 0 => exact passRight (passLeft (passRight (passLeft (passRight (finishSuffix endSuffix)))))
  | 1 => exact passLeft (passRight (finishSuffix endSuffix))
  | 2 => exact passRight (passLeft (passRight (passLeft (passRight (passLeft (passRight (passLeft (passRight (finishSuffix endSuffix)))))))))
  | 3 => exact passRight (passLeft (passRight (finishSuffix endSuffix)))
  | 4 => exact finishSuffix (childSuffix endSuffix)
  | 5 => exact passRight (passRight (passLeft (passRight (finishSuffix (childSuffix endSuffix)))))
  | 6 => exact passRight (passRight (passLeft (passRight (finishSuffix (childSuffix (childSuffix endSuffix))))))
  | 7 => exact passRight (passLeft (passRight (finishSuffix (childSuffix endSuffix))))
  | 8 => exact passRight (passRight (passLeft (passRight (finishSuffix (childSuffix endSuffix)))))
  | 9 => exact passRight (passLeft (passRight (finishSuffix (childSuffix endSuffix))))
  | 10 => exact passRight (passLeft (passRight (finishSuffix (childSuffix (childSuffix endSuffix)))))
  | j+11 => exact False.elim (by omega)

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
