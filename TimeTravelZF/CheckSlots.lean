import TimeTravelZF.CheckWitness

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def inRange (g i : Term n) := Internal.lower (size g) (.unary .succ i)

def value (e : Proof Δ (Travel.slot g i a)) : Proof Δ (.eq (Env.get g i) a) :=
  (Env.read _ _).eqTrans ((mapOne .pred e).eqTrans (predSucc _))

def available (h : Proof Δ (inRange g i)) : Proof Δ (Travel.slot g i (Env.get g i)) := by
  have ne : Proof Δ (nonzeroTerm (drop i g)) := by
    refine .impIntro (.impElim (PRA.under _ (diffLive h)) ?_)
    exact (Grid.dropSize _ _).symmEq.eqTrans ((mapOne Lists.size assumeEq).eqTrans sizeNil)
  have ds := (PairRange.nonempty ne).symmEq
  exact (cellSlot ds).eqTrans (mapOne .succ (Env.atCons ds).symmEq)

def popSub (h : Proof Δ (Travel.sub g ctx)) : Proof Δ (Travel.sub (pop g) ctx) := by
  refine Env.onList g ?_ ?_
  · have e : Proof (.eq g .zero :: Δ) (.eq g .zero) := assumeEq
    exact (mapTwo Lists.included ((popMap e).eqTrans Env.popZero) (.refl _)).eqTrans (subNil _)
  · have e := PairRange.nonempty (x := g) (Δ := nonzeroTerm g :: Δ) (.logical (.premise .zero))
    have tail := Proof.conjRight (uncons ((mapTwo Lists.included e (.refl ctx)).eqTrans (PRA.under _ h)))
    exact (mapTwo Lists.included ((popMap e.symmEq).eqTrans (popNode _ _)) (.refl _)).eqTrans tail

def dropSub (g ctx i : Term n) : Proof Δ (.imp (Travel.sub g ctx) (Travel.sub (drop i g) ctx)) := by
  let A := Formula.imp (Travel.sub (rise g) (rise ctx)) (Travel.sub (drop (.var 0) (rise g)) (rise ctx))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Travel.sub,drop,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((mapTwo Lists.included (dropZero g) (.refl ctx)).eqTrans assumeEq)
    · simp only [A,Travel.sub,drop,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro ((mapTwo Lists.included (dropNext _ _) (.refl _)).eqTrans
        (popSub (.impElim (.logical (.premise (.succ .zero))) assumeEq))))
  simpa only [A,Travel.sub,drop,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def included (h : Proof Δ (Travel.sub g ctx)) (e : Proof Δ (Travel.slot g i a)) :
    Proof Δ (mem ctx a) :=
  .conjLeft (uncons ((mapTwo Lists.included (slotCell e).symmEq (.refl ctx)).eqTrans
    (.impElim (dropSub g ctx i) h)))

def subsetSize (g h xs : Term n) :
    Proof Δ (.eq (size (Reindex.subset g h xs)) (size h)) :=
  (mapOne Lists.size (subsetEq _ _ _)).eqTrans
    (.conjRight ((sizeLaw grab).prove (sizeRules _) h .zero (pair g xs)))

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
