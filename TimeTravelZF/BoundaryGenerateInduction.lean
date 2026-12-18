import TimeTravelZF.BoundaryGenerateReplay
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

variable {extra : Program 3}

def current (k : Nat) (policy : Program 3) (g i : Term n) :=
  ready k (header g) (decode (word k policy g i))

def base (policy : Program 3) (pre : Proof Δ (incoming k (fst g) (prior g))) :
    Proof Δ (current k policy g .zero) := by
  let cfg := header g
  have step := Series.runEq (.conjLeft pre) (.conjLeft (.conjRight pre)) 3
  have params := Proof.conjRight (Proof.conjRight pre)
  have initialWords := (zeroEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _)
  exact transfer (src := seedRow k g (prior g)) (decodeEq initialWords)
    (.conjIntro step (pack (Reserve.initial cfg.budget cfg.archive cfg.height
      (.conjLeft params) (.conjRight params))))

def nextCurrent (old : Proof Δ (current k policy g i))
    (guard : Proof Δ (permitted k policy g i)) :
    Proof Δ (current k policy g (.unary .succ i)) :=
  History.next old (generatedStep ((nextEq _ _ _ _).eqTrans (updateEq _ _ _ _)) guard)

def holds (extra : Program 3) (g J i : Term n) := Formula.eq (.ternary extra g J i) .one

/-- A caller supplies a local rule only at a reached state strictly
before the requested horizon. The reserve and successful replay are
available to that rule. -/
structure Rule (k : Nat) (policy extra : Program 3) where
  step : ∀ {n : Nat} {Δ : List (Formula n)} (g J i : Term n),
    Proof Δ (Internal.lower J (.unary .succ i)) →
    Proof Δ (current k policy g i) → Proof Δ (holds extra g J i) →
    Proof Δ (.conj (permitted k policy g i) (holds extra g J (.unary .succ i)))

def progress (k : Nat) (policy extra : Program 3) (g J i : Term n) :=
  Formula.imp (current k policy g .zero) (.imp (holds extra g J .zero)
    (.imp (Internal.lower J i) (.conj (current k policy g i)
      (.conj (holds extra g J i) (Inputs.passes (checkCode k policy) i g)))))

def advance (rule : Rule k policy extra) (ih : Proof Δ (progress k policy extra g J i)) :
    Proof Δ (progress k policy extra g J (.unary .succ i)) := by
  let A := current k policy g .zero
  let B := holds extra g J .zero
  let C := Internal.lower J (.unary .succ i)
  let Γ := C :: B :: A :: Δ
  have le : Proof Γ C := assumeEq
  have start : Proof Γ A := .logical (.premise (.succ (.succ .zero)))
  have inv : Proof Γ B := .logical (.premise (.succ .zero))
  have before := Proof.impElim (.impElim (.impElim (PRA.under C (PRA.under B (PRA.under A ih)))
    start) inv) (withinPrev le)
  have out := rule.step g J i le (.conjLeft before) (.conjLeft (.conjRight before))
  have guard := Proof.conjLeft out
  exact .impIntro (.impIntro (.impIntro (.conjIntro (nextCurrent (.conjLeft before) guard)
    (.conjIntro (.conjRight out) ((Inputs.yes (giveGuard guard)).eqTrans
      (.conjRight (.conjRight before)))))))

theorem currentFree (k : Nat) (policy : Program 3) (g i : Term n) :
    QuantifierFree (current k policy g i) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))

set_option maxHeartbeats 1200000 in
theorem currentSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (g i : Term n) :
    (current k policy g i).subst σ = current k policy (g.subst σ) (i.subst σ) := by
  have logs := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).1
  have boards := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).2
  simp only [current,ready,header,chargedBody,Target.body,Target.pair,dots0,graph0,marks0,fuel0,
    pin0,origin,decode,word,resultAt,Deduction.state,Reserve.state,slot,time,Series.handle,
    companions,mem,pair,Return.ordinary,dot,Return.same,inBoard,width,Internal.lower,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,logs,boards]

theorem progressSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy extra : Program 3)
    (g J i : Term n) :
    (progress k policy extra g J i).subst σ =
      progress k policy extra (g.subst σ) (J.subst σ) (i.subst σ) := by
  simp only [progress,Formula.subst,currentSubst,holds,Internal.lower,Inputs.passes,Inputs.bad,
    Term.subst_ternary,Term.subst_binary,Term.subst_zero,Term.subst_one]

def iterateRule (rule : Rule k policy extra) (g J i : Term n) :
    Proof Δ (progress k policy extra g J i) := by
  let A := progress k policy extra (rise g) (rise J) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (currentFree _ _ _ _) (.imp (.eq _ _) (.imp (.eq _ _)
      (.conj (currentFree _ _ _ _) (.conj (.eq _ _) (.eq _ _)))))) ?_ ?_
    · simp only [A,Formula.instantiate,progressSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.impIntro (.conjIntro (.logical (.premise (.succ (.succ .zero))))
        (.conjIntro (.logical (.premise (.succ .zero))) (Inputs.empty _ _)))))
    · simp only [A,atSuccessor,progressSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance rule (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,progressSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def verified (rule : Rule k policy extra) (pre : Proof Δ (incoming k (fst g) (prior g)))
    (inv : Proof Δ (holds extra g J .zero)) : Proof Δ (Inputs.passes (checkCode k policy) J g) :=
  .conjRight (.conjRight (.impElim (.impElim (.impElim (iterateRule rule g J J)
    (base policy pre)) inv) (withinSelf J)))

def replay (rule : Rule k policy extra) (pre : Proof Δ (incoming k (fst g) (prior g)))
    (inv : Proof Δ (holds extra g J .zero)) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (prefixClaim k policy g J i) :=
  run pre (verified rule pre inv) le

def replayInPRA (rule : Rule k policy extra) : Proof (n := 0) []
    (.all (.all (.all (.imp (incoming k (fst (.var 2)) (prior (.var 2)))
      (.imp (holds extra (.var 2) (.var 1) .zero)
        (.imp (Internal.lower (.var 1) (.var 0))
          (prefixClaim k policy (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact replay rule (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
