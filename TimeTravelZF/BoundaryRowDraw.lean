import TimeTravelZF.BoundaryRowCode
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
variable {M D₀ : Term n}

theorem substStage {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i : Term n) :
    (stage k M p b x i).subst σ =
      stage k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [stage,output,Permanent.run,runBatch,Target.pair,batchCode,Target.packed,pagesAt,boardAt,point,
    width,fst,snd,tl,pair,Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_one]

def invariant (k : Nat) (M p b x i : Term n) :=
  Formula.imp (inBoard k b x) (stage k M p b x i)

theorem substInvariant {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i : Term n) :
    (invariant k M p b x i).subst σ =
      invariant k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [invariant,inBoard,Internal.lower,width,Formula.subst,substStage,
    Term.subst_binary,Term.subst_unary]

def uniform (k : Nat) (M p b x i : Term n) :
    Proof Δ (invariant k M p b x i) := by
  let A := invariant k (rise M) (rise p) (rise b) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substInvariant,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (firstStage _ _ assumeEq)
    · simp only [A,atSuccessor,substInvariant,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (nextStage
        (.impElim (.logical (.premise (.succ .zero))) assumeEq)))
  simpa only [A,Formula.instantiate,substInvariant,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def success (M p i : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (stage k M p b x i) := .impElim (uniform _ _ _ _ _ _) hx

def nonempty (k : Nat) (b x i : Term n) :
    Proof Δ (nonzeroTerm (batchCode k b x i)) :=
  liveEq (consCode k b x i _ (.refl _)).symmEq (nodeLive _ _)

def charged (d g m c j : Term n) := Target.body d g m (pair c j)

def answer (k : Nat) (M p b x i : Term n) :=
  pair (pagesAt k M p b x i) (boardAt k M p b x i)

def draw (M p i : Term n) (hx : Proof Δ (inBoard k (charged d g m c j) x)) :
    let b := charged d g m c j
    Proof Δ (.eq (paid k M p d g m c j (batchCode k b x i))
      (.unary .succ (answer k M p b x i))) :=
  (Target.charge (Machine.batchFold k) M p d g m c j _ (nonempty _ _ _ _)).eqTrans
    (Target.finish (.conjLeft (success M p i hx)))

def replay (i : Term n)
    (prev : Proof Δ (.eq (resultAt k M t) (.unary .succ (Target.board p d g m (.unary .succ c) j))))
    (hx : Proof Δ (inBoard k (charged d g m c j) x)) :
    let b := charged d g m c j
    Proof Δ (.eq (resultAt k M (addMove k t .draw (batchCode k b x i)))
      (.unary .succ (answer k M p b x i))) :=
  Permanent.advance .draw prev (draw M p i hx)

def legal (i : Term n)
    (prev : Proof Δ (.eq (resultAt k M t) (.unary .succ (Target.board p d g m (.unary .succ c) j))))
    (hx : Proof Δ (inBoard k (charged d g m c j) x)) :
    Proof Δ (.eq (.binary (game k).legal M
      (addMove k t .draw (batchCode k (charged d g m c j) x i))) .one) :=
  Permanent.legal (replay i prev hx)

end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
