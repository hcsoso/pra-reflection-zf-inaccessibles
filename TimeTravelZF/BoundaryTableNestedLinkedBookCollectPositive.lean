import TimeTravelZF.BoundaryTableNestedLinkedBookCollectPulse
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

namespace Clocked
open Travel.Inputs.Archive
open Region
variable {dst : Row n} {P Q : Term n}

open Zero.PR
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.Saved

def atBoard (src : Row n) := Inputs.inRange src.log .zero

def appended (p b : Term n) : Proof Δ (Inputs.inRange (savedPage p b) .zero) :=
  extendBound (Grid.inside (Series.pageLast p b)) (incBound (fitOfGap (zeroAdd _)))

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (atBoard src)) :
    Proof Δ (atBoard dst) :=
  replaceBound (mapOne Lists.size (Proof.conjLeft eq)).symmEq (.refl _) old

def written (hx : Proof Δ (inBoard k b x)) (M p i : Term n) :
    Proof Δ (Inputs.inRange (pagesAt k M p b x i) .zero) := by
  refine Orient.split (.eq i .zero) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    have eq := fromCode (k := k) (b := b) (x := x) (i := i)
      (mapThree insCode (mapOne .succ e) (.refl _) (.refl _))
      (firstOutput M p (PRA.under _ hx))
    exact replaceBound (mapOne Lists.size (leftField (readBack eq))).symmEq (.refl _) (appended _ _)
  · have e : Proof (nonzeroTerm i :: Δ) (nonzeroTerm i) := .logical (.premise .zero)
    have eq := fromCode (k := k) (b := b) (x := x) (i := i)
      (mapThree insCode (mapOne .succ (.impElim (zeroCases _) e)) (.refl _) (.refl _))
      (nextOutput (success M p (.unary .pred i) (PRA.under _ hx)))
    exact replaceBound (mapOne Lists.size (leftField (readBack eq))).symmEq (.refl _) (appended _ _)

def numeral (ok : Proof Δ (Batch.allowed k src x))
    (out : Proof Δ (.eq R (encode (Batch.write k cfg src x i)))) :
    Proof Δ (atBoard (decode R)) :=
  matched (src := Batch.write k cfg src x i) (decodeEq out)
    (written (Batch.chargedLive (Proof.conjRight ok)) _ _ _)

def move (old : Proof Δ (atBoard src)) (ok : Proof Δ (History.transition k cfg src dst x)) :
    Proof Δ (atBoard dst) :=
  Grid.inside (Pages.step (Inputs.available old) ok)

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z)) (old : Proof Δ (atBoard (decode v))) :
    Proof Δ (atBoard (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact move (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact numeral (.impElim (.conjRight (PRA.under B ok)) choice) eq

def advanceWord (out : Proof Δ (.eq R (Batch.Mixed.update k a v z)))
    (ok : Proof Δ (Batch.Mixed.guard k a v z)) (old : Proof Δ (atBoard (decode v))) :
    Proof Δ (atBoard (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact batchStep eq (.impElim (.conjLeft (PRA.under A ok)) choice) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    exact Batch.Mixed.splitPaid (PRA.under B out) (PRA.under B ok) choice
      (fun _ eq => matched (src := Insertion.issue k (config a) (decode v) (snd z))
        (decodeEq eq) (appended _ _))
      (fun _ eq => matched (src := Batch.Roofs.write k (config a) (decode v) (.unary .succ (snd z)))
        (decodeEq eq) (replaceBound (mapOne Lists.size
          (Series.Dynamic.nextPages k (config a).budget (decode v).log (debit (decode v).board) (snd z))).symmEq
          (.refl _) (appended _ _)))

def atTime (k : Nat) (policy : Program 3) (g i : Term n) :=
  atBoard (Batch.Mixed.now k policy g i)

def beginAt (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ (atTime k policy (Launch.root k c a) .zero) := by
  let g := Launch.root k c a
  have rows := decodeEq ((Batch.Mixed.startEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _))
  exact matched (src := seedRow k g (prior g)) rows
    (appended _ _)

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
  simp only [claim,atTime,atBoard,Inputs.inRange,Internal.lower,size,Generate.decode,Batch.Mixed.now,Batch.Mixed.reg,
    fst,snd,Inputs.passes,Inputs.bad,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def inductionProof (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (claim k policy g i) := by
  let A := claim k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (progress (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def reached (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (Launch.root k c a))) :
    Proof Δ (atTime k policy (Launch.root k c a) i) :=
  .impElim (.impElim (inductionProof _ _ _ _) (beginAt _ _ _ _)) steps

end Clocked
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
