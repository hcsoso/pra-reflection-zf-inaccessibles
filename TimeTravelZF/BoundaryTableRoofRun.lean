import TimeTravelZF.BoundaryRoofSeries
import TimeTravelZF.BoundarySequence
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)


namespace Series.Dynamic
open Zero.PR
variable {M : Term n}

/-- The index counts the links. Even index zero creates one roof. -/
def batchCode (i : Term n) := Term.unary roofsCode (.unary .succ i)

def consCode (i : Term n) :
    Proof Δ (.eq (batchCode i) (cell (roof .zero) (.unary roofsCode i))) := by
  let op := nodeCode.apply₂ (nodeCode.apply₂ (.zero 2) (.zero 2)) (.proj 1)
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary roofsCode i) Fin.elim0)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  exact (Proof.equation (.recSucc (.zero 0) op Fin.elim0 i)).eqTrans
    (binaryComp .nodeCode _ (.proj 1) xs (binaryComp .nodeCode _ _ xs z z) (.equation (.proj 1 xs)))

def firstCode : Proof (n := n) Δ (.eq (batchCode .zero) (cell (roof .zero) .zero)) := by
  let op := nodeCode.apply₂ (nodeCode.apply₂ (.zero 2) (.zero 2)) (.proj 1)
  have nil : Proof Δ (.eq (.unary roofsCode .zero) .zero) :=
    (Proof.equation (.recZero (.zero 0) op Fin.elim0)).eqTrans (.equation (.zero _))
  exact (consCode .zero).eqTrans (mapTwo .nodeCode (.refl _) nil)

def put (k : Nat) (M p b flag : Term n) := afterBirth k M p b flag (roofLabel k b .zero)

def point (k : Nat) (b i : Term n) := Term.binary .add (width k b) i

def output (k : Nat) (M p b i : Term n) :=
  Permanent.run k M (pair p b) (batchCode i)

def pagesAt (k : Nat) (M p b i : Term n) := fst (tl (output k M p b i))
def boardAt (k : Nat) (M p b i : Term n) := snd (tl (output k M p b i))

def stage (k : Nat) (M p b i : Term n) :=
  Formula.conj (.eq (output k M p b i)
    (packed .one (pair (pagesAt k M p b i) (boardAt k M p b i))))
    (.eq (width k (boardAt k M p b i)) (.unary .succ (point k b i)))

def readBack (eq : Proof Δ (.eq t (packed .one (pair u v)))) :
    Proof Δ (.eq (tl t) (pair u v)) :=
  (mapOne .rightCode (mapOne .pred eq)).eqTrans (Script.Scan.tailEq _ _)

def leftField (e : Proof Δ (.eq t (pair a b))) : Proof Δ (.eq (fst t) a) :=
  (mapOne .leftCode e).eqTrans (pairFields.left _ _)

def rightField (e : Proof Δ (.eq t (pair a b))) : Proof Δ (.eq (snd t) b) :=
  (mapOne .rightCode e).eqTrans (pairFields.right _ _)

def assemble (eq : Proof Δ (.eq (output k M p b i) (packed .one (pair u v))))
    (w : Proof Δ (.eq (width k v) (.unary .succ (point k b i)))) :
    Proof Δ (stage k M p b i) := by
  have e := readBack eq
  exact .conjIntro (eq.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (leftField e).symmEq (rightField e).symmEq)))
    ((mapOne (Machine.width k) (rightField e)).eqTrans w)

def fromCode (eq : Proof Δ (.eq (batchCode i) a))
    (ok : Proof Δ (.eq (Permanent.run k M (pair p b) a) t)) :
    Proof Δ (.eq (output k M p b i) t) :=
  (mapTwo (Lists.fold Machine.beginBatch (Machine.stepBatch (Machine.birthCode k)))
    eq (.refl _)).eqTrans ok


def firstOutput (k : Nat) (M p b : Term n) :
    Proof Δ (.eq (output k M p b .zero)
      (packed .one (pair (savedPage p b) (put k M p b .zero)))) :=
  fromCode firstCode (Permanent.step
    (Target.start (Machine.birthCode k) M (pair p b)) (roofPlan _ (fitOfGap (zeroAdd _))))

def nextOutput (ok : Proof Δ (stage k M p b i)) :
    let u := pagesAt k M p b i
    let v := boardAt k M p b i
    Proof Δ (.eq (output k M p b (.unary .succ i))
      (packed .one (pair (savedPage u v) (put k M u v .one)))) :=
  fromCode (consCode _) (Permanent.step (.conjLeft ok) (roofPlan _ (fitOfGap (zeroAdd _))))

def firstStage (k : Nat) (M p b : Term n) : Proof Δ (stage k M p b .zero) :=
  assemble (firstOutput k M p b)
    ((widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (addZero _).symmEq))

def nextStage (ok : Proof Δ (stage k M p b i)) :
    Proof Δ (stage k M p b (.unary .succ i)) :=
  assemble (nextOutput ok) ((widthAfter _ _ _ _ _ _ _ _).eqTrans
    (mapOne .succ ((Proof.conjRight ok).eqTrans (addSucc _ _).symmEq)))

theorem substStage {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b i : Term n) :
    (stage k M p b i).subst σ =
      stage k (M.subst σ) (p.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [stage,output,Permanent.run,runBatch,Target.pair,batchCode,Target.packed,pagesAt,boardAt,point,
    width,fst,snd,tl,pair,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one]


def uniform (k : Nat) (M p b i : Term n) : Proof Δ (stage k M p b i) := by
  let A := stage k (rise M) (rise p) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,substStage,dropRise,Term.subst,Fin.cases_zero]
      exact firstStage _ _ _ _
    · simp only [A,atSuccessor,substStage,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (nextStage (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substStage,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def initialPages (k : Nat) (M p b : Term n) :
    Proof Δ (.eq (pagesAt k M p b .zero) (savedPage p b)) :=
  leftField (readBack (firstOutput k M p b))

def initialBoard (k : Nat) (M p b : Term n) :
    Proof Δ (.eq (boardAt k M p b .zero) (put k M p b .zero)) :=
  rightField (readBack (firstOutput k M p b))

def nextPages (k : Nat) (M p b i : Term n) :
    Proof Δ (.eq (pagesAt k M p b (.unary .succ i))
      (savedPage (pagesAt k M p b i) (boardAt k M p b i))) :=
  leftField (readBack (nextOutput (uniform k M p b i)))

def nextBoard (k : Nat) (M p b i : Term n) :
    Proof Δ (.eq (boardAt k M p b (.unary .succ i))
      (put k M (pagesAt k M p b i) (boardAt k M p b i) .one)) :=
  rightField (readBack (nextOutput (uniform k M p b i)))

def nonempty (i : Term n) : Proof Δ (nonzeroTerm (batchCode i)) :=
  liveEq (consCode i).symmEq (nodeLive _ _)

def charged (d g m c j : Term n) := Target.body d g m (pair c j)

def answer (k : Nat) (M p b i : Term n) :=
  pair (pagesAt k M p b i) (boardAt k M p b i)

def draw (M p i : Term n) :
    let b := charged d g m c j
    Proof Δ (.eq (paid k M p d g m c j (batchCode i))
      (.unary .succ (answer k M p b i))) :=
  (Target.charge (Machine.batchFold k) M p d g m c j _ (nonempty i)).eqTrans
    (Target.finish (.conjLeft (uniform k M p (charged d g m c j) i)))

def replay (i : Term n)
    (prev : Proof Δ (.eq (resultAt k M t) (.unary .succ (Target.board p d g m (.unary .succ c) j)))) :
    let b := charged d g m c j
    Proof Δ (.eq (resultAt k M (addMove k t .draw (batchCode i)))
      (.unary .succ (answer k M p b i))) :=
  Permanent.advance .draw prev (draw M p i)

def legal (i : Term n)
    (prev : Proof Δ (.eq (resultAt k M t) (.unary .succ (Target.board p d g m (.unary .succ c) j)))) :
    Proof Δ (.eq (.binary (game k).legal M
      (addMove k t .draw (batchCode i))) .one) :=
  Permanent.legal (replay i prev)


def legalLaw (k : Nat) (M t p d g m c j i : Term n) :=
  Formula.imp (.eq (resultAt k M t) (.unary .succ (Target.board p d g m (.unary .succ c) j)))
    (.eq (.binary (game k).legal M (addMove k t .draw (batchCode (.unary .succ i)))) .one)

def legalInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (legalLaw k (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (legal _ assumeEq)

end Series.Dynamic
end TimeTravelZF.Inaccessible.Deduction.Permanent
