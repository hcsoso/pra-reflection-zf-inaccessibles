import TimeTravelZF.BoundaryCoverage
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def leLast (lt : Proof Δ (Inputs.inRange (snoc d b) z)) :
    Proof Δ (Internal.lower (Travel.size d) z) :=
  replaceBound (predSucc _) (.refl _)
    (Birth.predLower (replaceBound (Birth.length _ _) (.refl _) lt))

def earlierSnoc (old : Proof Δ (earlier d)) (new : Proof Δ (before (Travel.size d) b)) :
    Proof Δ (earlier (snoc d b)) := by
  refine earlierBuild fun {P i} lt => ?_
  let k := Travel.size d
  refine casesOf (P := Internal.lower i k) (Q := upper i k) (Internal.compare i k) ?_ ?_
  · have e := PairRange.antisymm (PRA.under (Internal.lower i k) (leLast lt)) assumeEq
    have hit := (mapTwo Lists.lookup (.refl _) e.symmEq).eqTrans (Birth.last d b)
    have a := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (Inputs.value hit)))
    exact (mapTwo Lists.included a (mapOne Lists.indices e.symmEq)).eqTrans
      (PRA.under _ (PRA.under P new))
  · have hit := Inputs.available (i := i) (g := d) (Δ := upper i k :: P :: Δ)
      (PairRange.strictBound assumeEq)
    have a := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
      (Inputs.value (Birth.keep b hit))))
    exact (mapTwo Lists.included a (.refl _)).eqTrans
      (earlierRead (PRA.under _ (PRA.under P old)) hit)

def oldSlot (lt : Proof Δ (Inputs.inRange (snoc d b) z))
    (pos : Proof Δ (Internal.lower z (.unary .succ x))) :
    Proof Δ (slot d x (Env.get (snoc d b) x)) := by
  have h : Proof Δ (Inputs.inRange d x) :=
    fitOfGap ((addAssoc (.unary .succ x) (.binary .sub z (.unary .succ x))
      (.binary .sub (Travel.size d) z)).symmEq.eqTrans
        ((mapTwo .add pos (.refl _)).eqTrans (leLast lt)))
  have hit := Inputs.available h
  exact hit.eqTrans (mapOne .succ (Inputs.value (Birth.keep b hit)).symmEq)

def appendEdge (ok : Proof Δ (covers d m))
    (hist : Proof Δ (.eq (Travel.history b) (Grid.indices (Travel.size d))))
    (fresh : Proof Δ (.imp (.eq (fst b) .one)
      (mem r (pair (.unary .pred (Travel.size d)) (Travel.size d)))))
    (lt : Proof Δ (Inputs.inRange (snoc d b) z))
    (pos : Proof Δ (Internal.lower z (.unary .succ x)))
    (h : Proof Δ (companion x (Env.get (snoc d b) x) (Env.get (snoc d b) z))) :
    Proof Δ (mem (Travel.cat m r) (pair x z)) := by
  let k := Travel.size d
  have hx := oldSlot lt pos
  refine casesOf (P := Internal.lower z k) (Q := upper z k) (Internal.compare z k) ?_ ?_
  · let P := Internal.lower z k
    have e := PairRange.antisymm (PRA.under P (leLast lt)) assumeEq
    have hit := (mapTwo Lists.lookup (.refl _) e.symmEq).eqTrans (Birth.last d b)
    have hb := Inputs.value hit
    have hist' := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode hb))).eqTrans
      ((PRA.under P hist).eqTrans (mapOne Lists.indices e))
    have prev := predecessor (PRA.under P pos) (PRA.under P (earlierRead (.conjLeft ok) hx))
      hist' (PRA.under P h)
    have flag := (mapOne .leftCode hb.symmEq).eqTrans (PRA.under P (Journey.marker h).1)
    have mark := Proof.impElim (PRA.under P fresh) flag
    have eq := mapTwo .pairCode ((mapOne .pred e).eqTrans prev) e
    exact Grid.catRight m ((mapTwo Lists.member (.refl r) eq.symmEq).eqTrans mark)
  · let P := upper z k
    have hit := Inputs.available (i := z) (g := d) (Δ := P :: Δ) (PairRange.strictBound assumeEq)
    have hz := hit.eqTrans (mapOne .succ (Inputs.value (Birth.keep b hit)).symmEq)
    exact Grid.catLeft r (readMark (PRA.under P ok) (PRA.under P hx) hz (PRA.under P h))

def extendBoard (ok : Proof Δ (covers d m))
    (hist : Proof Δ (.eq (Travel.history b) (Grid.indices (Travel.size d))))
    (fresh : Proof Δ (.imp (.eq (fst b) .one)
      (mem r (pair (.unary .pred (Travel.size d)) (Travel.size d))))) :
    Proof Δ (covers (snoc d b) (Travel.cat m r)) := by
  have early : Proof Δ (before (Travel.size d) b) :=
    (mapTwo Lists.included hist (.refl _)).eqTrans
      (.conjLeft (diagonalLaw.prove diagonalRules _ .zero .zero))
  refine build (earlierSnoc (.conjLeft ok) early) fun {P Q x z} lt pos => .impIntro ?_
  exact appendEdge (PRA.under _ (PRA.under Q (PRA.under P ok)))
    (PRA.under _ (PRA.under Q (PRA.under P hist)))
    (PRA.under _ (PRA.under Q (PRA.under P fresh)))
    (PRA.under _ lt) (PRA.under _ pos) assumeEq
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
