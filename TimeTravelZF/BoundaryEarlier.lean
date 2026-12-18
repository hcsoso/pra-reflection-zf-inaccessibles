import TimeTravelZF.BoundaryTripProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def before (i a : Term n) := Travel.sub (history a) (Grid.indices i)
def indexOf (ok : Proof Δ (before i a)) (hit : Proof Δ (mem (history a) x)) :
    Proof Δ (Internal.lower i (.unary .succ x)) :=
  Color.indexBound (Inputs.included ok (Reindex.search hit))

def keyBefore (ok : Proof Δ (before z b)) (h : Proof Δ (companion x a b)) :
    Proof Δ (Internal.lower z (.unary .succ x)) :=
  indexOf ok (.conjLeft (uncons (Journey.inclusions (Journey.marker h).2).2))

def newbornBefore (N s t : Term n) : Proof Δ (before (count s) (newborn N s t)) := by
  have e : Proof Δ (.eq (history (newborn N s t)) (Grid.indices (count s))) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  exact (mapTwo Lists.included e (.refl _)).eqTrans
    (.conjLeft (diagonalLaw.prove diagonalRules _ .zero .zero))

def predecessor (pos : Proof Δ (Internal.lower z (.unary .succ x)))
    (old : Proof Δ (before x a)) (hist : Proof Δ (.eq (history b) (Grid.indices z)))
    (h : Proof Δ (companion x a b)) : Proof Δ (.eq (.unary .pred z) x) := by
  have nz : Proof Δ (nonzeroTerm z) := .impIntro (.impElim (PRA.under _ (diffLive pos))
    ((mapTwo .sub assumeEq (.refl _)).eqTrans (zeroSub _)))
  have e : Proof Δ (.eq z (.unary .succ (.unary .pred z))) := .impElim (zeroCases _) nz
  have last := Grid.changeMem (hist.eqTrans (mapOne Lists.indices e)) (Grid.indexHere _)
  have hit := Inputs.included (Journey.inclusions (Journey.marker h).2).1 (Reindex.search last)
  refine Grid.splitMem hit (.impIntro (Proof.symmEq assumeEq)) (.impIntro (.absurd ?_))
  have lt := indexOf (PRA.under (mem (history a) (.unary .pred z)) old) assumeEq
  have ge := replaceBound (.refl _) (PRA.under _ e.symmEq) lt
  exact .impElim (PRA.under _ (diffLive pos)) ((mapTwo .sub (.refl _) ge.symmEq).eqTrans (subBound _ _))

def earlyAt (d i : Term n) := before i (Env.get d i)
def earlySchema : Formula 2 := earlyAt (.var 1) (.var 0)
theorem earlyFree : QuantifierFree earlySchema := .eq _ _
theorem earlyInst (d i : Term n) :
    earlySchema.subst (Fin.cases i (Fin.cases d Fin.elim0)) = earlyAt d i := by
  simp only [earlySchema,earlyAt,before,Travel.sub,Travel.history,snd,Env.get,Grid.indices,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  all_goals rfl

def earlyTest := Test.code earlySchema
def earlier (d : Term n) := Inputs.passes earlyTest (Travel.size d) d

def earlierRead (ok : Proof Δ (earlier d)) (hit : Proof Δ (slot d i a)) :
    Proof Δ (before i a) := by
  have h : Proof Δ (earlyAt d i) := by
    rw [← earlyInst]
    exact (Test.correct _ earlyFree).take (Inputs.read ok (Grid.inside hit))
  have e := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (Inputs.value hit)))
  exact (mapTwo Lists.included e.symmEq (.refl _)).eqTrans h

def earlierBuild (f : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (Inputs.inRange d i) →
    Proof (P :: Δ) (earlyAt d i)) : Proof Δ (earlier d) := by
  refine Inputs.certify (.impIntro ?_)
  have h := f (i := Inputs.witness earlyTest (Travel.size d) d)
    (P := Inputs.inRange d (Inputs.witness earlyTest (Travel.size d) d)) assumeEq
  rw [← earlyInst] at h
  exact (Test.correct _ earlyFree).give h
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
