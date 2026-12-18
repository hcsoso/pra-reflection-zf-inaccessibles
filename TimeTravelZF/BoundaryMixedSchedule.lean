import TimeTravelZF.BoundaryMixedStream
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

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Mixed

/-- At time zero emit the initial bank batch. At time one read the four-roof
batch from the seed. Each later time reads one more generated move. -/
def emit (k : Nat) (policy : Program 3) (g i : Term n) :=
  Term.ternary .ifZero i (firstMove k) (hd ((now k policy g (.unary .pred i)).tape))

def schedule (k : Nat) (policy : Program 3) : Program 3 :=
  Inputs.Test.term (emit k policy (.var 1) (.var 2))

def emitEq (k : Nat) (policy : Program 3) (N g i : Term n) :
    Proof Δ (.eq (.ternary (schedule k policy) N g i) (emit k policy g i)) := by
  have e : (emit k policy (.var 1) (.var 2)).subst (triple N g i) = emit k policy g i := by
    simp only [emit,firstMove,Source.cell,Action.tag,BankSeed.births,Permanent.insert,batch,roof,hd,now,decode,reg,snd,Term.subst_ternary,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (triple N g i) _

def trace (k : Nat) (policy : Program 3) (N g i : Term n) :=
  historyTerm i N g (game k).snoc (schedule k policy)

def firstEq (k : Nat) (policy : Program 3) (N g : Term n) :
    Proof Δ (.eq (trace k policy N g (.unary .succ .zero)) (BankSeed.tape k)) := by
  have move := (emitEq (Δ := Δ) k policy N g .zero).eqTrans (zeroBranch _ _)
  exact (historyNext _ _ _ _ _).eqTrans (mapTwo (game k).snoc (historyBase _ _ _ _) move)

def further (k : Nat) (policy : Program 3) (N g i : Term n) :
    Proof Δ (.eq (trace k policy N g (amount i))
      (.binary (game k).snoc (trace k policy N g (.unary .succ i)) (hd ((now k policy g i).tape)))) := by
  have move := (emitEq (Δ := Δ) k policy N g (.unary .succ i)).eqTrans
    ((succBranch _ _ _).eqTrans (mapOne .leftCode (mapOne .pred
      (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
        (mapTwo (runCode k policy) (predSucc _) (.refl g)))))))))
  exact (historyNext _ _ _ _ _).eqTrans (mapTwo (game k).snoc (.refl _) move)

def setup (policy : Program 3) (N : Term n) (prev : Proof Δ (.eq (prior g) (BankSeed.tape k))) :
    Proof Δ (.eq (trace k policy N g (amount .zero)) ((now k policy g .zero).tape)) := by
  have row := decodeEq ((startEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _))
  have eq := lastTape (src := seedRow k g (prior g)) row
  have seed := capture (k := k) (act := .draw) (t := prior g) (a := Series.batchAt (header g).height 4) eq
  exact (further k policy N g .zero).eqTrans ((mapTwo (game k).snoc
    ((firstEq _ _ _ _).eqTrans prev.symmEq) (.refl _)).eqTrans seed)


def alignedRun (k : Nat) (policy : Program 3) (N g i : Term n) :=
  Formula.conj (active k policy g i) (.eq (trace k policy N g (amount i)) (now k policy g i).tape)

def inductionClaim (k : Nat) (policy : Program 3) (N g i : Term n) :=
  Formula.imp (alignedRun k policy N g .zero)
    (.imp (Inputs.passes (check k policy) i g) (alignedRun k policy N g i))

def progress (ih : Proof Δ (inductionClaim k policy N g i)) :
    Proof Δ (inductionClaim k policy N g (.unary .succ i)) := by
  let A := alignedRun k policy N g .zero
  let B := Inputs.passes (check k policy) (.unary .succ i) g
  have tests : Proof (B :: A :: Δ) B := assumeEq
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous tests)
  have out := advanceSafe (Proof.conjLeft old) (read (Inputs.lastTest tests))
  exact .impIntro (.impIntro (.conjIntro (.conjLeft out)
    ((further k policy N g (.unary .succ i)).eqTrans
      ((mapTwo (game k).snoc (.conjRight old) (.refl _)).eqTrans (.conjRight out)))))

theorem alignedFree (k : Nat) (policy : Program 3) (N g i : Term n) :
    QuantifierFree (alignedRun k policy N g i) :=
  .conj (.conj (.conj (.eq _ _) (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))) (.eq _ _)

set_option maxHeartbeats 1600000 in
theorem claimSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (N g i : Term n) :
    (inductionClaim k policy N g i).subst σ =
      inductionClaim k policy (N.subst σ) (g.subst σ) (i.subst σ) := by
  have logs := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).1
  have boards := fun (N h u j : Term n) (len : Nat) => (seriesSubst σ k N h u j len).2
  simp only [inductionClaim,alignedRun,active,safe,ready,header,chargedBody,Target.body,Target.pair,
    dots0,graph0,marks0,fuel0,pin0,origin,decode,now,reg,resultAt,Deduction.state,Reserve.state,
    Travel.slot,time,Series.handle,companions,mem,pair,Return.ordinary,dot,Return.same,inBoard,width,
    Internal.lower,fst,snd,Prefix.Check.stateSubst,trace,historyTerm,amount,Inputs.passes,Inputs.bad,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst_ternary,
    logs,boards]

def inductionProof (k : Nat) (policy : Program 3) (N g i : Term n) :
    Proof Δ (inductionClaim k policy N g i) := by
  let A := inductionClaim k policy (rise N) (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (alignedFree _ _ _ _ _) (.imp (.eq _ _) (alignedFree _ _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (progress (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def reached (steps : Proof Δ (Inputs.passes (check k policy) i (root k c a))) :
    Proof Δ (alignedRun k policy (limit c) (root k c a) i) :=
  .impElim (.impElim (inductionProof _ _ _ _ _)
    (.conjIntro (beginSafe k policy c a) (setup policy _ (readRoot k c a).tape))) steps
end Mixed
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
