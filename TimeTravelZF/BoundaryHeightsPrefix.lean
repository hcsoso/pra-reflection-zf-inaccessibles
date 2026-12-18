import TimeTravelZF.BoundaryHeightsMixed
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

namespace Capped
open Travel.Inputs.Archive
open Region
variable {dst : Row n} {P Q : Term n}

def seeded (k : Nat) (N : Term n) : Proof Δ (Heights.state k (BankSeed.log k N) (BankSeed.board k N)) :=
  Heights.planned (.unary .succ N) .one
    (Heights.roofs (.unary .succ N) .zero (fitOfGap (zeroAdd _)) (Heights.initial k N) 2)
    (insertPlan (BankSeed.atW k N))

def rootState (k : Nat) (c a : Term n) :
    Proof Δ (Heights.state k (header (Launch.root k c a)).archive (header (Launch.root k c a)).base) := by
  have F := Launch.readRoot (Δ := Δ) k c a
  exact Heights.rewriteState F.log F.baseEq
    (Heights.replaceControls _ (Heights.rewriteState (.refl _) (Frame.unpack _).symmEq
      (seeded k (Launch.amount c))))

def atTime (k : Nat) (policy : Program 3) (g i : Term n) :=
  atBoard k (Batch.Mixed.now k policy g i)

def beginAt (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ (atTime k policy (Launch.root k c a) .zero) := by
  let g := Launch.root k c a
  have pre := incomingRoot (Δ := Δ) k c a
  have rows := decodeEq ((Batch.Mixed.startEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _))
  exact Heights.matched (src := seedRow k g (prior g)) rows
    (Heights.roofs _ _ (.conjLeft (.conjRight pre)) (rootState _ _ _) 4)

def claim (k : Nat) (policy : Program 3) (g i : Term n) :=
  Formula.imp (atTime k policy g .zero)
    (.imp (Inputs.passes (Batch.Mixed.check k policy) i g) (atTime k policy g i))

def progress (ih : Proof Δ (claim k policy g i)) :
    Proof Δ (claim k policy g (.unary .succ i)) := by
  let A := atTime k policy g .zero
  let B := Inputs.passes (Batch.Mixed.check k policy) (.unary .succ i) g
  have tests : Proof (B :: A :: Δ) B := assumeEq
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous tests)
  exact .impIntro (.impIntro (advanceWord (Batch.Mixed.succEq _ _ _ _)
    (Batch.Mixed.read (Inputs.lastTest tests)) old))

theorem claimSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (g i : Term n) :
    (claim k policy g i).subst σ = claim k policy (g.subst σ) (i.subst σ) := by
  simp only [claim,atTime,atBoard,stateSubst,Generate.decode,Batch.Mixed.now,Batch.Mixed.reg,
    fst,snd,Inputs.passes,Inputs.bad,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def inductionProof (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (claim k policy g i) := by
  let A := claim k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _))
      (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (progress (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def reached (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (Launch.root k c a))) :
    Proof Δ (atTime k policy (Launch.root k c a) i) :=
  .impElim (.impElim (inductionProof _ _ _ _) (beginAt _ _ _ _)) steps

def limitAt (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (Launch.root k c a)))
    (hx : Proof Δ (inBoard k (Batch.Mixed.now k policy (Launch.root k c a) i).board x)) :
    Proof Δ (Internal.lower (.numeral k) (level k (Batch.Mixed.now k policy (Launch.root k c a) i).board x)) :=
  Heights.boundAt (.conjLeft (reached steps)) hx

def law (k : Nat) (policy : Program 3) (c a i x : Term n) :=
  let g := Launch.root k c a
  let b := (Batch.Mixed.now k policy g i).board
  Formula.imp (Inputs.passes (Batch.Mixed.check k policy) i g)
    (.imp (inBoard k b x) (Internal.lower (.numeral k) (level k b x)))

def limitInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law k policy (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (limitAt (.logical (.premise (.succ .zero))) assumeEq))

end Capped
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
