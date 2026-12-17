import TimeTravelZF.BoundaryStageProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR
/-- A stage appends a nonempty finite list. This property concerns
the output alone and does not require success of the old replay. -/
structure TapeLaw (g : Program 3) where
  initial : ∀ {n : Nat} {Δ : List (Formula n)} (N p : Term n),
    Proof Δ (good (tapeAt g N p .zero))
  step : ∀ {n : Nat} {Δ : List (Formula n)} (N p i : Term n),
    Σ b : Term n, Proof Δ (productive b) ×
      Proof Δ (.eq (.binary Batch.extend (tapeAt g N p i) b) (tapeAt g N p (.unary .succ i)))

def iterationLaw (seed : Program 1) (l : List Birth) (op f : Program 3) :
    TapeLaw (iterate (beginWith seed l) (compose op Batch.extend chunkCode) f) where
  initial := by
    intro n Δ N p
    have e := (baseRow (Δ := Δ) (beginWith seed l) (compose op Batch.extend chunkCode) f N p).eqTrans
      (beginEq seed l N p)
    exact goodEq ((mapOne .rightCode e).eqTrans (pairFields.right _ _)).symmEq
      (goodCons _ _ goodNil)
  step := by
    intro n Δ N p i
    let g := iterate (beginWith seed l) (compose op Batch.extend chunkCode) f
    let s := row g N p i
    let a := Term.ternary f N p i
    have e := (stepRow (Δ := Δ) (beginWith seed l) (compose op Batch.extend chunkCode) f N p i).eqTrans
      (combineEq op chunkCode N s a)
    exact ⟨_,chunk (.unary .pred (previous s)) a,
      ((mapOne .rightCode e).eqTrans (pairFields.right _ _)).symmEq⟩

def output (g : Program 3) (N p i : Term n) :=
  historyTerm i (.unary .succ N) p snocCode (extract g)

def outputStep (g : Program 3) (N p i : Term n) :
    Proof Δ (.eq (output g N p (.unary .succ i))
      (.binary .nodeCode (.binary Batch.readMove (tapeAt g N p (.unary .succ i)) i)
        (output g N p i))) :=
  (historyNext i (.unary .succ N) p snocCode (extract g)).eqTrans
    ((snocEq _ _).eqTrans (mapTwo .nodeCode (extractEq g N p i) (.refl _)))

def synchronized (g : Program 3) (N p i : Term n) :=
  let t := tapeAt g N p i
  Formula.conj (good t) (.conj (lower (.unary Lists.size t) i)
    (.eq (output g N p i) (.binary rebuild i t)))

variable {g : Program 3}
def atZero (law : TapeLaw g) (N p : Term n) :
    Proof Δ (synchronized g N p .zero) :=
  .conjIntro (law.initial N p) (.conjIntro (withinOf (zeroAdd _))
    ((historyBase (.unary .succ N) p snocCode (extract g)).eqTrans (rebuildZero _).symmEq))

def growBound {u : Term n} (h : Proof Δ (lower s i))
    (size : Proof Δ (.eq u (.binary .add s b))) (more : Proof Δ (Formula.eq b .zero).neg) :
    Proof Δ (lower u (.unary .succ i)) := by
  have e : Proof Δ (.eq b (.unary .succ (.unary .pred b))) := .impElim (zeroCases _) more
  have eq := size.eqTrans ((mapTwo .add (.refl s) e).eqTrans
    ((addSucc s _).eqTrans (succAdd s _).symmEq))
  exact withinExtend (TreeScan.incBound h) eq

def atNext (law : TapeLaw g) (N p i : Term n) (ih : Proof Δ (synchronized g N p i)) :
    Proof Δ (synchronized g N p (.unary .succ i)) := by
  obtain ⟨b,hb,eq⟩ := law.step (Δ := Δ) N p i
  let t := tapeAt g N p i
  let u := tapeAt g N p (.unary .succ i)
  have h := resultCongr N t i b eq (batchExtension N t i b (.conjLeft hb))
  have bound : Proof Δ (lower (.unary Lists.size t) i) := .conjLeft (.conjRight ih)
  have same := Proof.impElim (.conjLeft (.conjRight (.conjRight h))) bound
  have old : Proof Δ (.eq (output g N p i) (.binary rebuild i u)) :=
    (Proof.conjRight (.conjRight ih)).eqTrans same.symmEq
  exact .conjIntro (.impElim (.conjLeft (.conjRight h)) (.conjLeft ih))
    (.conjIntro (growBound bound (.conjLeft h) (.conjRight hb))
      ((outputStep g N p i).eqTrans ((mapTwo .nodeCode (.refl _) old).eqTrans
        (rebuildNext i u).symmEq)))

end TimeTravelZF.Inaccessible.Deduction
