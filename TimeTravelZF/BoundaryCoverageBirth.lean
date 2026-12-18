import TimeTravelZF.BoundaryCoverageStep
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def change (ds : Proof Δ (.eq d u)) (ms : Proof Δ (.eq m v)) (h : Proof Δ (covers u v)) :
    Proof Δ (covers d m) :=
  .conjIntro ((mapTwo (Inputs.check earlyTest) (mapOne Lists.size ds) ds).eqTrans (.conjLeft h))
    ((mapTwo (Inputs.check rowTest) (mapOne Lists.size ds) (mapTwo .pairCode ds ms)).eqTrans
      (.conjRight h))

def emptyBoard (m : Term n) : Proof Δ (covers .zero m) :=
  .conjIntro ((mapTwo (Inputs.check earlyTest) sizeNil (.refl _)).eqTrans (Inputs.empty _ _))
    ((mapTwo (Inputs.check rowTest) sizeNil (.refl _)).eqTrans (Inputs.empty _ _))

def histDot (a t c g : Term n) : Proof Δ (.eq (Travel.history (dot a t c g)) g) :=
  (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.right _ _)

def first (N : Term n) : Proof Δ (covers (Source.cell (Source.dot0 N) .zero) .zero) := by
  have hist := (histDot (Δ := Δ) .one .zero N .zero).eqTrans Target.historyZero.symmEq
  have early : Proof Δ (before (Travel.size .zero) (Source.dot0 N)) :=
    (mapTwo Lists.included hist (.refl _)).eqTrans
      (.conjLeft (diagonalLaw.prove diagonalRules _ .zero .zero))
  refine change (snocNil _).symmEq (.refl _) (build
    (earlierSnoc (.conjLeft (emptyBoard .zero)) early) ?_)
  intro P Q x z lt pos
  have impossible := diffLive (Grid.inside (oldSlot lt pos))
  exact .absurd (.impElim impossible ((mapTwo .sub sizeNil (.refl _)).eqTrans (zeroSub _)))

def second (N : Term n) : Proof Δ (covers
    (Source.cell (Source.dot0 N) (Source.cell (Source.dot1 N) .zero)) Target.link01) := by
  let d := Source.cell (Source.dot0 N) .zero
  have len := Target.singletonSize (Δ := Δ) (Source.dot0 N)
  have hist : Proof Δ (.eq (Travel.history (Source.dot1 N)) (Grid.indices (Travel.size d))) :=
    (histDot .one .one N (Source.cell .zero .zero)).eqTrans
      (Target.indicesOne.symmEq.eqTrans (mapOne Lists.indices len.symmEq))
  have listEq := (snocCons (Δ := Δ) (Source.dot0 N) .zero (Source.dot1 N)).eqTrans
    (mapTwo .nodeCode (.refl _) (snocNil _))
  refine change listEq.symmEq (catNil _).symmEq (extendBoard (first N) hist (.impIntro ?_))
  have e := mapTwo .pairCode ((mapOne .pred len).eqTrans (predSucc _)) len
  exact PRA.under _ ((mapTwo Lists.member (.refl Target.link01) e).eqTrans (memHead _ _))

def roof (N s : Term n) (ok : Proof Δ (covers (dots s) m)) :
    Proof Δ (covers (snoc (dots s) (fresh N s))
      (Travel.cat m (Target.mark (View.raised (dots s))))) := by
  refine extendBoard ok (freshHist N s) (.impIntro ?_)
  have len := View.mappedSize (Δ := Δ) View.liftDot (dots s) .zero
  have e := mapTwo .pairCode (mapOne .pred len) len
  exact PRA.under _ ((mapTwo Lists.member (.refl (Target.mark (View.raised (dots s))))
    e.symmEq).eqTrans (memHead _ _))

def insert (N s t : Term n) (ok : Proof Δ (covers (dots s) m)) (live : Proof Δ (nonzeroTerm t)) :
    Proof Δ (covers (snoc (dots s) (newborn N s t)) (Travel.cat m .zero)) := by
  refine extendBoard ok (histDot _ _ _ _) (.impIntro ?_)
  have e : Proof Δ (.eq (fst (newborn N s t)) .zero) :=
    (pairFields.left _ _).eqTrans ((mapThree .ifZero (.impElim (zeroCases _) live)
      (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  exact .absurd (.impElim (.succNotZero .zero) (assumeEq.symmEq.eqTrans (PRA.under _ e)))
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
