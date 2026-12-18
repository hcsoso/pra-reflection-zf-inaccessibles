import TimeTravelZF.BoundaryViewCheck
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}
namespace View
open Script.Scan TreeScan Target
open Source (cell)
variable {d r x y j g k m c u v : Term n}

def dotEq (x : Term n) :
    Proof Δ (.eq (Travel.dot (Travel.fst x) (Travel.stamp x) (Travel.credit x) (Travel.history x)) x) :=
  (mapTwo .pairCode (.refl _) ((mapTwo .pairCode (.refl _)
    (PairRange.allPairs _)).eqTrans (PairRange.allPairs _))).eqTrans (PairRange.allPairs _)

def liftAny (x : Term n) :
    Proof Δ (.eq (.binary liftDot x .zero)
      (pair .zero (Travel.dot (Travel.fst x) (Travel.stamp x)
        (.unary .succ (Travel.credit x)) (Travel.history x)))) :=
  (mapTwo liftDot (dotEq x).symmEq (.refl _)).eqTrans (liftEq _ _ _ _)

def validLift (x : Term n) :
    Proof Δ (Travel.Inputs.Archive.Entries.valid levelTest .zero (.binary liftDot x .zero)) := by
  have e := (mapOne .leftCode (liftAny (Δ := Δ) x)).eqTrans (pairFields.left _ _)
  exact (levelTestEq _).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def validAt (h : Proof Δ (Travel.Inputs.inRange (raised d) i)) :
    Proof Δ (Travel.Inputs.Archive.Entries.valid levelTest .zero (Env.get (raised d) i)) := by
  have lo := replaceBound (mappedSize liftDot d .zero) (.refl _) h
  have old := Travel.Inputs.available (g := d) (i := i) lo
  have eq := Travel.Inputs.value (Travel.mappedSlot liftDot .zero old)
  exact (mapTwo levelTest eq (.refl _)).eqTrans (validLift _)

def flatRaised (d : Term n) : Proof Δ (flat (raised d)) :=
  Travel.Inputs.Archive.Entries.build (.impIntro (validAt (d := d) assumeEq))

def raisedBirth (N s t p : Term n)
    (len : Proof Δ (.eq (.unary Lists.size (Travel.fst s)) (.unary Lists.size p))) :
    let d := Travel.dots s
    Proof Δ (.eq (raised (Travel.snoc d (Travel.Birth.newborn N s t)))
      (savedPage (raised d) (stamp (.unary .succ N) p (raised d) (Travel.Birth.flag t)))) := by
  let d := Travel.dots s
  let x := Travel.Birth.newborn N s t
  have h := (mapTwo (Lists.transform liftDot) (extendEq (cell x .zero) d) (.refl .zero)
    (Δ := Δ)).eqTrans (mappedSave liftDot d x)
  have hist := mapOne Lists.indices (mappedSize (Δ := Δ) liftDot d .zero).symmEq
  have dot := (liftEq (Δ := Δ) (Travel.Birth.flag t) (.unary Lists.size (Travel.fst s)) N
    (Travel.Grid.indices (Travel.Birth.count s))).eqTrans
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
        (mapTwo .pairCode len (mapTwo .pairCode (.refl _) hist))))
  exact h.eqTrans (mapTwo Lists.append (.refl _) (mapTwo .nodeCode dot (.refl _)))

def matchingBoard (s m : Term n) :=
  Target.body (raised (Travel.dots s)) (Travel.Birth.diagram s) m (Travel.Birth.controls s)

def currentEq (s m : Term n) : Proof Δ (same (Travel.snd s) (matchingBoard s m)) := by
  have eq : Proof Δ (.eq (pair (Travel.dots s) (pair (Travel.Birth.diagram s)
      (Travel.Birth.controls s))) (Travel.snd s)) :=
    (mapTwo .pairCode (.refl _) (PairRange.allPairs _)).eqTrans (PairRange.allPairs _)
  exact (mapTwo old eq.symmEq (.refl _)).eqTrans (sameOf _ _ (.refl _) (.refl _))

def roofSame (N s p m c z : Term n)
    (past : Proof Δ (pages (Travel.fst s) p))
    (cond : Target.Marked c .one z (raised (Travel.dots s)) Δ) :
    Proof Δ (same (Travel.Birth.page N s .zero)
      (closedRoof (.unary .succ N) p (matchingBoard s m) c)) := by
  have h := roofGraph (.unary .succ N) p _ m (Travel.Birth.controls s) c z s
    (flatRaised _) cond (mappedSize _ _ _)
  have changed := raisedBirth N s .zero p (pageLength past)
  have ds := changed.eqTrans (mapTwo Lists.append (.refl _)
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (zeroBranch _ _) (.refl _))) (.refl _)))
  exact (sameOf (Travel.cat m z) (Travel.Birth.controls s) ds
    (.refl (Travel.Birth.update s .zero))).eqTrans (mapTwo new h.symmEq (.refl _))

def roofPages (s p m : Term n) (past : Proof Δ (pages (Travel.fst s) p)) :
    Proof Δ (pages (Travel.snoc (Travel.fst s) (Travel.snd s)) (savedPage p (matchingBoard s m))) :=
  (mapTwo (Lists.transform old) (extendEq _ _) (.refl _)).eqTrans (save past (currentEq _ _))
end View

end TimeTravelZF.Inaccessible.Deduction
