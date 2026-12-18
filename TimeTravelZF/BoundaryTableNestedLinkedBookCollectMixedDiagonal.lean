import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSynthesisDispatch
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

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace MixedDiagonal
open Reflexivity

def atBoard (k : Nat) (src : Row n) := onBoard k src.log src.board

def written (hx : Proof Δ (inBoard k b x)) (M p i : Term n) :
    Proof Δ (onBoard k (pagesAt k M p b x i) (boardAt k M p b x i)) :=
  Color.Checked.build (fun {_} => Prefix.Check.diagonal _ M p i (PRA.under _ hx))

def inserted (k : Nat) (cfg : Header n) (src : Row n) (x : Term n) :
    Proof Δ (atBoard k (Insertion.issue k cfg src x)) := by
  let b := debit src.board
  let j := level k b x
  let u := Insertion.firstRoof k cfg.budget src.log b x j
  exact afterDiagonal (k := k) (N := cfg.budget) (p := Insertion.secondLog k cfg.budget src.log b x)
    (b := u) (c := .one) (i := j) (f := .one) (e := .binary (Machine.upperEdges k) u j) _ (.refl _)

def numeral (ok : Proof Δ (Batch.allowed k src x))
    (out : Proof Δ (.eq R (encode (Batch.write k cfg src x i)))) :
    Proof Δ (atBoard k (decode R)) :=
  matched (src := Batch.write k cfg src x i) (decodeEq out)
    (written (Batch.chargedLive (Proof.conjRight ok)) _ _ _)

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact Reflexivity.next (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact numeral (.impElim (.conjRight (PRA.under B ok)) choice) eq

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
      (fun _ eq => matched (src := Insertion.issue k (Generate.config a) (decode v) (snd z))
        (decodeEq eq) (inserted _ _ _ _))
      (fun _ eq => matched (src := Batch.Roofs.write k (Generate.config a) (decode v) (.unary .succ (snd z)))
        (decodeEq eq) (afterDiagonal _ (Series.Dynamic.nextBoard k (Generate.config a).budget
          (decode v).log (debit (decode v).board) (snd z))))

def atTime (k : Nat) (policy : Program 3) (g i : Term n) :=
  atBoard k (Batch.Mixed.now k policy g i)

def beginAt (k : Nat) (policy : Program 3) (g : Term n) :
    Proof Δ (atTime k policy g .zero) := by
  let h := header g
  have rows := decodeEq ((Batch.Mixed.startEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _))
  exact matched (src := seedRow k g (prior g)) rows (roofs k h.budget h.archive h.base h.height 3)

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
  simp only [claim,atTime,atBoard,onBoard,Color.Checked.diagonal,snapshot,archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,Travel.Birth.count,Travel.dots,controls,parts,
    mapped,indices,width,pair,size,Generate.decode,Batch.Mixed.now,Batch.Mixed.reg,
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

def reached (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i g)) :
    Proof Δ (atTime k policy g i) :=
  .impElim (.impElim (inductionProof _ _ _ _) (beginAt _ _ _)) steps

def diagonalInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.imp (Inputs.passes (Batch.Mixed.check k policy) (.var 0) (.var 1))
      (atTime k policy (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.impIntro (reached (.logical (.premise .zero)))))

end MixedDiagonal

end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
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
