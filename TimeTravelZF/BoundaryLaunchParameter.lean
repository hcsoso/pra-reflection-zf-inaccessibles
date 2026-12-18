import TimeTravelZF.BoundaryLaunchHistory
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


def parameter (k : Nat) (fuel : Program 1) : Program 1 :=
  Inputs.Test.term (root k (.unary fuel (.var 0)) (.var 0))

set_option maxHeartbeats 1600000 in
theorem rootSubst (k : Nat) (fuel : Program 1) (p : Term n) :
    (root k (.unary fuel (.var 0)) (.var 0)).subst (Fin.cases p Fin.elim0) =
      root k (.unary fuel p) p := by
  simp only [root,packInput,limit,amount,BankSeed.log,BankSeed.board,BankSeed.before,BankSeed.priorPages,
    BankSeed.tape,BankSeed.births,Permanent.insert,insertLabel,level,pages,Permanent.second,Permanent.first,opening,
    Permanent.table,afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,
    savedPage,chargedBody,Target.body,Target.pair,parts,companions,addMove,
    Action.tag,Source.cell,roof,batch,pair,fst,snd,Term.subst_binary,Term.subst_unary,
    Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
  all_goals rfl

def parameterEq (k : Nat) (fuel : Program 1) (p : Term n) :
    Proof Δ (.eq (.unary (parameter k fuel) p) (root k (.unary fuel p) p)) := by
  rw [← rootSubst]
  exact Inputs.Test.termEq (Fin.cases p Fin.elim0) _

def adapt (f : Program 3) (u : Program 1) : Program 3 :=
  f.apply₃ (.proj 0) (u.apply₁ (.proj 1)) (.proj 2)

def adaptEq (f : Program 3) (u : Program 1) (N p i : Term n) :
    Proof Δ (.eq (.ternary (adapt f u) N p i) (.ternary f N (.unary u p) i)) := by
  let ys := triple N p i
  exact ternaryComp f (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    (unaryComp u (.proj 1) ys (.equation (.proj 1 ys))) (.equation (.proj 2 ys))

def sameHistory (snoc : Program 2) (f : Program 3) (u : Program 1) (N p i : Term n) :=
  Formula.eq (historyTerm i N p snoc (adapt f u)) (historyTerm i N (.unary u p) snoc f)

theorem sameSubst {m : Nat} (σ : Fin n → Term m) (snoc : Program 2) (f : Program 3)
    (u : Program 1) (N p i : Term n) :
    (sameHistory snoc f u N p i).subst σ =
      sameHistory snoc f u (N.subst σ) (p.subst σ) (i.subst σ) := by
  simp only [sameHistory,historyTerm,Formula.subst,Term.subst_ternary,Term.subst_unary]

def adaptHistory (snoc : Program 2) (f : Program 3) (u : Program 1) (N p i : Term n) :
    Proof Δ (sameHistory snoc f u N p i) := by
  let A := sameHistory snoc f u (rise N) (rise p) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,sameSubst,dropRise,Term.subst,Fin.cases_zero]
      exact (historyBase _ _ _ _).eqTrans (historyBase _ _ _ _).symmEq
    · simp only [A,atSuccessor,sameSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((historyNext _ _ _ _ _).eqTrans
        ((mapTwo snoc assumeEq (adaptEq f u _ _ _)).eqTrans (historyNext _ _ _ _ _).symmEq))
  simpa only [A,Formula.instantiate,sameSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
