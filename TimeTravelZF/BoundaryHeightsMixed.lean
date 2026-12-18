import TimeTravelZF.BoundaryHeightsRows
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

def atBoard (k : Nat) (src : Row n) := Heights.state k src.log src.board

def numeral (ok : Proof Δ (Batch.allowed k src x))
    (out : Proof Δ (.eq R (encode (Batch.write k cfg src x i))))
    (old : Proof Δ (atBoard k src)) : Proof Δ (atBoard k (decode R)) :=
  Heights.matched (src := Batch.write k cfg src x i) (decodeEq out)
    (afterDraw cfg.budget i (Batch.chargedLive (Proof.conjRight ok)) (debitState old))

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact Heights.next (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact numeral (.impElim (.conjRight (PRA.under B ok)) choice) eq (PRA.under B old)

def insertState (cfg : Header n) (ok : Proof Δ (Insertion.allowed k src x))
    (old : Proof Δ (atBoard k src)) :
    Proof Δ (atBoard k (Insertion.issue k cfg src x)) := by
  let b := debit src.board
  let a := level k b x
  let N := cfg.budget
  let t := Insertion.base k N src.log b x
  let v := Insertion.firstRoof k N src.log b x a
  have le := Proof.conjRight (Proof.conjRight ok)
  have first := Heights.birth N .zero .zero (.binary (Machine.insertEdges k) b x) (debitState old) le
  have second := Heights.birth N .one .one (.binary (Machine.upperEdges k) t a) first le
  exact Heights.birth N .one .one (.binary (Machine.upperEdges k) v a) second le

def roofLaw (k : Nat) (M p b i : Term n) :=
  Formula.imp (Heights.state k p b)
    (Heights.state k (Series.Dynamic.pagesAt k M p b i) (Series.Dynamic.boardAt k M p b i))

theorem substRoof {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b i : Term n) :
    (roofLaw k M p b i).subst σ =
      roofLaw k (M.subst σ) (p.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [roofLaw,stateSubst,Series.Dynamic.pagesAt,Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,
    runBatch,Target.pair,Series.Dynamic.batchCode,pair,tl,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary]

def roofFirst (k : Nat) (M p b : Term n) :
    Proof Δ (roofLaw k M p b .zero) :=
  .impIntro (Heights.rewriteState (Series.Dynamic.initialPages _ _ _ _)
    (Series.Dynamic.initialBoard _ _ _ _)
    (Heights.birth _ _ _ _ (.logical (.premise .zero)) (fitOfGap (zeroAdd _))))

def roofStep (ih : Proof Δ (roofLaw k M p b i)) :
    Proof Δ (roofLaw k M p b (.unary .succ i)) :=
  .impIntro (Heights.rewriteState (Series.Dynamic.nextPages _ _ _ _ _)
    (Series.Dynamic.nextBoard _ _ _ _ _)
    (Heights.birth _ _ _ _ (.impElim (PRA.under _ ih) (.logical (.premise .zero))) (fitOfGap (zeroAdd _))))

def roofAll (k : Nat) (M p b i : Term n) :
    Proof Δ (roofLaw k M p b i) := by
  let A := roofLaw k (rise M) (rise p) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp
      (.conj (.eq _ _) (.eq _ _))
      (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substRoof,dropRise,Term.subst,Fin.cases_zero]
      exact roofFirst _ _ _ _
    · simp only [A,atSuccessor,substRoof,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (roofStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substRoof,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def advanceWord (out : Proof Δ (.eq R (Batch.Mixed.update k a v z)))
    (ok : Proof Δ (Batch.Mixed.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact batchStep eq (.impElim (.conjLeft (PRA.under A ok)) choice) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    exact Batch.Mixed.splitPaid (PRA.under B out) (PRA.under B ok) choice
      (fun h eq => Heights.matched (decodeEq eq)
        (insertState _ h (PRA.under _ (PRA.under B old))))
      (fun _ eq => Heights.matched (src := Batch.Roofs.write k (config a) (decode v) (.unary .succ (snd z)))
        (decodeEq eq) (.impElim (roofAll _ _ _ _ _) (debitState (PRA.under _ (PRA.under B old)))))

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
