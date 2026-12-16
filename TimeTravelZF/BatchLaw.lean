import TimeTravelZF.TapeRebuild

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def whole (N t : Term n) := Term.binary replayP (.unary historyOf t) N

def batchResult (N t i b u : Term n) :=
  Formula.conj (.eq (.unary Lists.size u) (.binary .add (.unary Lists.size t) (.unary Lists.size b)))
    (.conj (.imp (good t) (good u))
      (.conj (.imp (lower (.unary Lists.size t) i) (.eq (.binary rebuild i u) (.binary rebuild i t)))
        (.eq (whole N u) (.ternary runBlock N (whole N t) b))))

def batchLaw (N t i b : Term n) := batchResult N t i b (.binary Batch.extend t b)

def resultCongr {x y : Term n} (N t i b : Term n) (e : Proof Δ (.eq x y))
    (h : Proof Δ (batchResult N t i b x)) : Proof Δ (batchResult N t i b y) := by
  let A := batchResult (rise N) (rise t) (rise i) (rise b) (.var 0)
  have inst (z : Term n) : A.instantiate z = batchResult N t i b z := by
    simp only [A, batchResult, good, lower, whole, Formula.instantiate, Formula.subst,
      Term.subst_binary, Term.subst_ternary, Term.subst_unary, dropRise, Term.subst, Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e
  rw [inst]
  exact h

def lawCongr {x y : Term n} (N t i : Term n) (e : Proof Δ (.eq x y))
    (h : Proof Δ (batchLaw N t i x)) : Proof Δ (batchLaw N t i y) := by
  let A := batchLaw (rise N) (rise t) (rise i) (.var 0)
  have inst (z : Term n) : A.instantiate z = batchLaw N t i z := by
    simp only [A, batchLaw, batchResult, good, lower, whole, Formula.instantiate, Formula.subst,
      Term.subst_binary, Term.subst_ternary, Term.subst_unary, dropRise, Term.subst, Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e
  rw [inst]
  exact h

def batchNil (N t i : Term n) : Proof Δ (batchLaw N t i .zero) := by
  apply resultCongr N t i .zero (extendNil t).symmEq
  exact .conjIntro ((mapTwo .add (.refl _) sizeNil).eqTrans (addZero _)).symmEq
    (.conjIntro (.impIntro (.logical (.premise .zero)))
      (.conjIntro (.impIntro (.refl _)) (runNil _ _).symmEq))

def withinExtend {s i u d : Term n} (h : Proof Δ (lower s i))
    (e : Proof Δ (.eq u (.binary .add s d))) : Proof Δ (lower u i) :=
  withinOf ((addAssoc i (.binary .sub s i) d).symmEq.eqTrans
    ((mapTwo .add h (.refl d)).eqTrans e.symmEq))

def batchCons (N t i m b : Term n) (h : Proof Δ (batchLaw N t i b)) :
    Proof Δ (batchLaw N t i (.binary .nodeCode m b)) := by
  let u := Term.binary Batch.extend t b
  apply resultCongr N t i _ (extendCons t m b).symmEq
  have sz := Proof.conjLeft h
  have rest := Proof.conjRight h
  have both := Proof.conjRight rest
  refine .conjIntro ?_ (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) ?_))
  · exact (sizeCons m u).eqTrans ((mapOne .succ sz).eqTrans
      ((addSucc _ _).symmEq.eqTrans (mapTwo .add (.refl _) (sizeCons m b).symmEq)))
  · exact goodCons m u (.impElim (PRA.under _ (.conjLeft rest)) (.logical (.premise .zero)))
  · have bound : Proof (lower (.unary Lists.size t) i :: Δ) (lower (.unary Lists.size t) i) :=
      .logical (.premise .zero)
    exact (Proof.impElim (rebuildStable m u i) (withinExtend bound (PRA.under _ sz))).eqTrans
      (.impElim (PRA.under _ (.conjLeft both)) bound)
  · exact (replayCons N m u).eqTrans ((mapThree tick (.refl _) (.conjRight both) (.refl m)).eqTrans
      (runCons N _ m b).symmEq)

/-- Induction is on the number of reconstructed moves. No decoding assumption on
arbitrary list codes enters the induction. -/
def batchRebuilt (N t i b j : Term n) :
    Proof Δ (batchLaw N t i (.binary rebuild j b)) := by
  let A := batchLaw (rise N) (rise t) (rise i) (.binary rebuild (.var 0) (rise b))
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _))
      (.conj (.imp (.eq _ _) (.eq _ _)) (.eq _ _)))) ?_ ?_
    · simp only [A, batchLaw, batchResult, good, lower, whole, Formula.instantiate, Formula.subst,
      Term.subst_binary, Term.subst_ternary, Term.subst_unary, dropRise, Term.subst, Fin.cases_zero]
      exact lawCongr _ _ _ (rebuildZero _).symmEq (batchNil _ _ _)
    · simp only [A, batchLaw, batchResult, good, lower, whole, atSuccessor, Formula.subst,
      Term.subst_binary, Term.subst_ternary, Term.subst_unary, stepRise, Term.subst, Fin.cases_zero]
      exact .impIntro (lawCongr _ _ _ (rebuildNext _ _).symmEq
        (batchCons _ _ _ _ _ (.logical (.premise .zero))))
  simpa only [A, batchLaw, batchResult, good, lower, whole, Formula.instantiate, Formula.subst,
      Term.subst_binary, Term.subst_ternary, Term.subst_unary, dropRise, Term.subst, Fin.cases_zero] using
    Proof.allElim j h

def batchExtension (N t i b : Term n) (hb : Proof Δ (good b)) :
    Proof Δ (batchLaw N t i b) :=
  lawCongr N t i hb (batchRebuilt N t i b _)

end TimeTravelZF.Aux.Replay.Numeric.Internal
