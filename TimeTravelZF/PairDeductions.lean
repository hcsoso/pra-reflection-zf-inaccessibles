import TimeTravelZF.CoordinateCases

/-! Both projections of a pair are derived simultaneously. On the
diagonal the offset equals or exceeds the root, so the zero branch
must be used. All equations below are objects of the PRA calculus. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def decoded (p x y : Term n) : Formula n :=
  .conj (.eq (.unary .leftCode p) x) (.eq (.unary .rightCode p) y)

def decodeLow {p x y : Term n} (e : Proof Δ (.eq p (.binary .add (sq x) (.binary .add x y))))
    (rt : Proof Δ (.eq (.unary .rootCode p) x)) : Proof Δ (decoded p x y) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have off := decodeOffset e rt
  have test := (binaryComp .sub rootCode offsetP xs rt off).eqTrans (subBound x y)
  exact .conjIntro (takeZero _ rootCode offsetP xs test rt)
    (takeZero _ (sub.apply₂ offsetP rootCode) rootCode xs test
      ((binaryComp .sub offsetP rootCode xs off rt).eqTrans (cancelFirst x y)))

def decodeHigh {p x y d : Term n} (e : Proof Δ (.eq p (.binary .add (sq y) x)))
    (rt : Proof Δ (.eq (.unary .rootCode p) y))
    (diff : Proof Δ (.eq (.binary .sub y x) (.unary .succ d))) :
    Proof Δ (decoded p x y) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have off := decodeOffset e rt
  have test := (binaryComp .sub rootCode offsetP xs rt off).eqTrans diff
  exact .conjIntro (takeSucc _ rootCode offsetP xs test off)
    (takeSucc _ (sub.apply₂ offsetP rootCode) rootCode xs test rt)

def lowPair {x y r : Term n} (le : Proof Δ (.eq (.binary .add y r) x)) :
    Proof Δ (decoded (.binary .pairCode x y) x y) := by
  have test := (mapTwo .sub (.refl y) le.symmEq).eqTrans (subBound y r)
  have eq := (pairOpen (Δ := Δ) x y).eqTrans
    ((mapThree .ifZero test (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (addAssoc (sq x) x y)))
  have pad := (addAssoc (Δ := Δ) x y r).eqTrans (mapTwo .add (.refl x) le)
  exact decodeLow eq ((mapOne .rootCode eq).eqTrans (rootInterval _ _ _ pad))

def highPair {x y r : Term n} (lt : Proof Δ (.eq (.binary .add x (.unary .succ r)) y)) :
    Proof Δ (decoded (.binary .pairCode x y) x y) := by
  have test := (mapTwo .sub lt.symmEq (.refl x)).eqTrans (cancelFirst x _)
  have eq := (pairOpen (Δ := Δ) x y).eqTrans
    ((mapThree .ifZero test (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  have pad := (addAssoc (Δ := Δ) x (.unary .succ r) y).symmEq.eqTrans
    (mapTwo .add lt (.refl y))
  exact decodeHigh eq ((mapOne .rootCode eq).eqTrans (rootInterval _ _ _ pad)) test

def pairDeductions (x y : Term n) : Proof Δ (decoded (.binary .pairCode x y) x y) :=
  casesOf (P := lower x y) (Q := upper x y) (Internal.compare x y)
    (lowPair (r := .binary .sub x y) assumeEq)
    (highPair (r := .unary .pred (.binary .sub y x)) assumeEq)

def pairFields : Fields where
  left x y := .conjLeft (pairDeductions x y)
  right x y := .conjRight (pairDeductions x y)

def replayNext (seed : Program 1) (d t : Program 3) (h m N : Term n) :
    let r := Program.Replay.replay seed d t
    Proof Δ (.eq (.binary r (.binary .nodeCode h m) N)
      (.ternary (Program.Replay.advance d t) N (.binary r h N) m)) :=
  pairFields.replayNode seed d t h m N

def sourcePrefixes (test : Program 4) (h : (source test).OneMove) :
    Proof [] (source test).data.allFrames :=
  (source test).prefixesFromMove pairFields h

def sourceConsistency (test : Program 4) (h : (source test).OneMove) :
    Stopping.WithStop (Stopping.onHistories boardMoves.legal) Stopping.conZF :=
  (source test).consistency ((source test).toLocal pairFields h)

end TimeTravelZF.Aux.Replay.Numeric.Internal
