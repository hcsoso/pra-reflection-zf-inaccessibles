import TimeTravelZF.BoundaryGenerateLink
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

def guardSchema (k : Nat) (policy : Program 3) : Formula 2 := permitted k policy (.var 1) (.var 0)
def checkCode (k : Nat) (policy : Program 3) := Inputs.Test.code (guardSchema k policy)

theorem guardFree (k : Nat) (policy : Program 3) : QuantifierFree (guardSchema k policy) :=
  .imp (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) .falsum)
    (.imp (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) .falsum)
      (.conj (.imp (.eq _ _) .falsum) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))))

set_option maxHeartbeats 1400000 in
theorem guardSubst (k : Nat) (policy : Program 3) (g i : Term n) :
    (guardSchema k policy).subst (args i g) = permitted k policy g i := by
  simp only [guardSchema,permitted,commandGuard,drawGuard,resetGuard,travelGuard,opcode,grade,
    raw,choiceAt,word,header,decode,chargedBody,Target.body,Target.board,Target.pair,
    Permanent.tag,companions,mem,Return.ordinary,Return.tick,Return.history,Return.credit,
    Return.same,slot,Internal.lower,pair,fst,snd,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def readGuard (ok : Proof Δ (Inputs.ok (checkCode k policy) i g)) :
    Proof Δ (permitted k policy g i) := by
  rw [← guardSubst]
  exact (Inputs.Test.correct (args i g) (guardFree _ _)).take ok

def giveGuard (h : Proof Δ (permitted k policy g i)) :
    Proof Δ (Inputs.ok (checkCode k policy) i g) := by
  rw [← guardSubst] at h
  exact (Inputs.Test.correct (args i g) (guardFree _ _)).give h

def localProof (ok : Proof Δ (Inputs.passes (checkCode k policy) J g)) :
    Proof Δ (localCheck k (table k policy g J) J) := by
  refine .impIntro ?_
  exact link assumeEq (readGuard (Inputs.read (PRA.under _ ok) assumeEq))

def incoming (k : Nat) (a t : Term n) :=
  let cfg := config a
  let u := snd (snd (fst a))
  Formula.conj (.eq (resultAt k cfg.budget t)
    (.unary .succ (Target.board cfg.archive (fst u) (fst (snd u)) (fst (snd (snd u)))
      (.unary .succ (.unary .succ (fst (snd (snd (snd u)))))) (snd (snd (snd (snd u)))))))
    (.conj (Internal.lower (.numeral k) cfg.height)
      (.conj (inBoard k cfg.base cfg.domain) (inBoard k cfg.base cfg.graph)))

theorem numberSubst {m : Nat} (σ : Fin m → Term n) (k : Nat) :
    (Term.numeral k).subst σ = Term.numeral k := by
  induction k with
  | zero => exact Term.subst_zero _
  | succ k ih => rw [Term.numeral,Term.subst_unary,ih]; rfl

def initial (policy : Program 3) (J : Term n) (pre : Proof Δ (incoming k (fst g) (prior g))) :
    Proof Δ (starts k (table k policy g J) (prior g)) := by
  let P := incoming k (.var 0) (rise (prior g))
  have inst (a : Term n) : P.instantiate a = incoming k a (prior g) := by
    simp only [P,Formula.instantiate,incoming,config,chargedBody,Target.body,Target.board,
      Target.pair,resultAt,Deduction.state,inBoard,width,Internal.lower,pair,fst,snd,
      Formula.subst,Term.subst_binary,Term.subst_unary,numberSubst,dropRise,Term.subst,Fin.cases_zero]
  have top : Proof Δ (.eq (fst (table k policy g J)) (fst g)) := pairFields.left _ _
  have h : Proof Δ (incoming k (fst (table k policy g J)) (prior g)) := by
    rw [← inst]
    exact .replace P top.symmEq (by rw [inst]; exact pre)
  have s := Proof.conjRight h
  have t := Proof.conjRight s
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft s)
    (.conjIntro (.conjLeft t) (.conjIntro (.conjRight t) (initialRow _ _ _ _))))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
