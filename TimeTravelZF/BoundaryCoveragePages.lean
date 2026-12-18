import TimeTravelZF.BoundaryCoverageBirth
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def board (u v : Term n) := covers (fst u) (View.marksOf v)
def atPage (i w : Term n) := board (Env.get (fst w) i) (Env.get (snd w) i)
def pastSchema : Formula 2 := atPage (.var 0) (.var 1)
theorem pastFree : QuantifierFree pastSchema := .conj (.eq _ _) (.eq _ _)
theorem pastInst (i w : Term n) :
    pastSchema.subst (Fin.cases i (Fin.cases w Fin.elim0)) = atPage i w := by
  simp only [pastSchema,atPage,board,covers,earlier,Inputs.passes,Inputs.bad,Travel.size,
    View.marksOf,pair,fst,snd,Env.get,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst]
  all_goals rfl

def pastTest := Test.code pastSchema
def saved (a p : Term n) := Inputs.passes pastTest (Travel.size a) (pair a p)

def moveBoard (l : Proof Δ (.eq x u)) (r : Proof Δ (.eq y v)) (ok : Proof Δ (board u v)) :
    Proof Δ (board x y) :=
  change (mapOne .leftCode l) (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode r))) ok

def moveSaved (l : Proof Δ (.eq x u)) (r : Proof Δ (.eq y v)) (ok : Proof Δ (saved u v)) :
    Proof Δ (saved x y) :=
  (mapTwo (Inputs.check pastTest) (mapOne Lists.size l) (mapTwo .pairCode l r)).eqTrans ok

def readSaved (ok : Proof Δ (saved a p)) (hit : Proof Δ (slot a i u)) :
    Proof Δ (covers (fst u) (Journey.pageMarks p i)) := by
  have h : Proof Δ (atPage i (pair a p)) := by
    rw [← pastInst]
    exact (Test.correct _ pastFree).take (Inputs.read ok (Grid.inside hit))
  exact moveBoard (y := Env.get p i)
    ((mapTwo getDefault (pairFields.left a p) (.refl i)).eqTrans (Inputs.value hit)).symmEq
    (mapTwo getDefault (pairFields.right a p).symmEq (.refl i)) h

def certifySaved (f : ∀ {P : Formula n} {i : Term n}, Proof (P :: Δ) (Inputs.inRange a i) →
    Proof (P :: Δ) (board (Env.get a i) (Env.get p i))) : Proof Δ (saved a p) := by
  let i := Inputs.witness pastTest (Travel.size a) (pair a p)
  let P := Inputs.inRange a i
  refine Inputs.certify (.impIntro ?_)
  have h : Proof (P :: Δ) (atPage i (pair a p)) :=
    moveBoard (mapTwo getDefault (pairFields.left a p) (.refl i))
      (mapTwo getDefault (pairFields.right a p) (.refl i)) (f (P := P) (i := i) assumeEq)
  rw [← pastInst] at h
  exact (Test.correct _ pastFree).give h

def save (ok : Proof Δ (saved a p)) (len : Proof Δ (.eq (Travel.size a) (Travel.size p)))
    (now : Proof Δ (board u v)) : Proof Δ (saved (snoc a u) (snoc p v)) := by
  refine certifySaved fun {P i} lt => ?_
  let k := Travel.size a
  refine casesOf (P := Internal.lower i k) (Q := upper i k) (Internal.compare i k) ?_ ?_
  · let Q := Internal.lower i k
    have e := PairRange.antisymm (PRA.under Q (leLast lt)) assumeEq
    have j := e.symmEq.eqTrans (PRA.under Q (PRA.under P len))
    exact moveBoard (Inputs.value ((mapTwo Lists.lookup (.refl _) e.symmEq).eqTrans (Birth.last a u)))
      (Inputs.value ((mapTwo Lists.lookup (.refl _) j).eqTrans (Birth.last p v)))
      (PRA.under Q (PRA.under P now))
  · let Q := upper i k
    have hit := Inputs.available (i := i) (g := a) (Δ := Q :: P :: Δ) (PairRange.strictBound assumeEq)
    have eq := PRA.under Q (PRA.under P len)
    have alt := Inputs.available (i := i) (g := p)
      (replaceBound eq (.refl _) (Grid.inside hit))
    exact moveBoard (Inputs.value (Birth.keep u hit)) (Inputs.value (Birth.keep v alt))
      (readSaved (PRA.under Q (PRA.under P ok)) hit)

def savedNil : Proof Δ (saved .zero .zero) :=
  (mapTwo (Inputs.check pastTest) sizeNil (.refl _)).eqTrans (Inputs.empty _ _)

def twoPages (hu : Proof Δ (board u v)) (hw : Proof Δ (board w r)) :
    Proof Δ (saved (Source.cell u (Source.cell w .zero)) (Source.cell v (Source.cell r .zero))) := by
  have one := moveSaved (snocNil _).symmEq (snocNil _).symmEq (save savedNil (.refl _) hu)
  have len := (Target.singletonSize (Δ := Δ) u).eqTrans (Target.singletonSize v).symmEq
  have two := save one len hw
  exact moveSaved ((snocCons u .zero w).eqTrans (mapTwo .nodeCode (.refl _) (snocNil _))).symmEq
    ((snocCons v .zero r).eqTrans (mapTwo .nodeCode (.refl _) (snocNil _))).symmEq two
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
