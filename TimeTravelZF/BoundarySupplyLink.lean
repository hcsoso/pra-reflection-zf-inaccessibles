import TimeTravelZF.BoundarySupplyReturn
import TimeTravelZF.BoundaryChoiceKeep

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
open ChoiceBatch (Link)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

def law (k : Nat) (N p b x key mark u pivot l A B c C D i : Term n) :=
  Formula.imp (inBoard k b x)
    (.imp (ChoiceBatch.linked k N p b key mark u pivot l A B c C D)
      (ChoiceBatch.linked k N (pagesAt k N p b x i) (boardAt k N p b x i) key mark u pivot l A B c C D))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat)
    (N p b x key mark u pivot l A B c C D i : Term n) :
    (law k N p b x key mark u pivot l A B c C D i).subst σ =
      law k (N.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (key.subst σ) (mark.subst σ)
        (u.subst σ) (pivot.subst σ) (l.subst σ) (A.subst σ) (B.subst σ) (c.subst σ)
        (C.subst σ) (D.subst σ) (i.subst σ) := by
  simp only [law,ChoiceBatch.linked,companions,Return.ordinary,Return.same,mem,slot,dot,indices,
    inBoard,Internal.lower,pagesAt,boardAt,output,Permanent.run,runBatch,Target.pair,batchCode,
    width,pair,tl,fst,snd,Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_one]

def insert (d x : Term n) (old : Proof Δ (ChoiceBatch.linked k N p b key mark u pivot l A B c C D)) :
    Link Δ k N (savedPage p b) (put k N p b d x) key mark u pivot l A B c C D :=
  (ChoiceBatch.unpack old).add d (level k b x) .zero (.binary (Machine.insertEdges k) b x)

def first (k : Nat) (N p b x key mark u pivot l A B c C D : Term n) :
    Proof Δ (law k N p b x key mark u pivot l A B c C D .zero) := by
  let S := inBoard k b x
  let T := ChoiceBatch.linked k N p b key mark u pivot l A B c C D
  have hx : Proof (T :: S :: Δ) S := .logical (.premise (.succ .zero))
  have old : Proof (T :: S :: Δ) T := .logical (.premise .zero)
  have eq := readBack (firstOutput N p hx)
  exact .impIntro (.impIntro ((insert .zero x old).change (leftField eq) (rightField eq)).give)

def step (ih : Proof Δ (law k N p b x key mark u pivot l A B c C D i)) :
    Proof Δ (law k N p b x key mark u pivot l A B c C D (.unary .succ i)) := by
  let S := inBoard k b x
  let T := ChoiceBatch.linked k N p b key mark u pivot l A B c C D
  have hx : Proof (T :: S :: Δ) S := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under T (PRA.under S ih)) hx)
    (.logical (.premise .zero))
  have eq := readBack (nextOutput (success N p i hx))
  exact .impIntro (.impIntro ((insert .one (point k b i) old).change (leftField eq) (rightField eq)).give)

theorem free (k : Nat) (N p b key mark u pivot l A B c C D : Term n) :
    QuantifierFree (ChoiceBatch.linked k N p b key mark u pivot l A B c C D) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def all (k : Nat) (N p b x key mark u pivot l A B c C D i : Term n) :
    Proof Δ (law k N p b x key mark u pivot l A B c C D i) := by
  let S := law k (rise N) (rise p) (rise b) (rise x) (rise key) (rise mark) (rise u)
    (rise pivot) (rise l) (rise A) (rise B) (rise c) (rise C) (rise D) (.var 0)
  have h : Proof Δ (.all S) := by
    refine .induction S (.imp (.eq _ _) (.imp (free ..) (free ..))) ?_ ?_
    · simp only [S,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [S,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [S,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i h

def draw (i : Term n) (hx : Proof Δ (inBoard k b x))
    (old : Proof Δ (ChoiceBatch.linked k N p b key mark u pivot l A B c C D)) :
    Link Δ k N (pagesAt k N p (debit b) x i) (boardAt k N p (debit b) x i)
      key mark u pivot l A B c C D :=
  ChoiceBatch.unpack (.impElim (.impElim (all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (chargedLive hx))
    (ChoiceBatch.unpack old).pay.give)

def attached (k : Nat) (policy : Program 3) (g i key mark u pivot l A B c C D : Term n) :=
  let src := now k policy g i
  ChoiceBatch.linked k (header g).budget src.log src.board key mark u pivot l A B c C D

def afterSupply (h : Proof Δ (result k policy g i L w a b j z log))
    (old : Proof Δ (attached k policy g i key mark u pivot l A B c C D)) :
    Proof Δ (attached k policy g (.unary .succ i) key mark u pivot l A B c C D) := by
  have tail := Proof.conjRight (Proof.conjRight h)
  have eq := Proof.conjLeft tail
  have hx := Proof.conjLeft (Proof.conjRight (Proof.conjRight tail))
  exact ((draw j hx old).change (.conjLeft eq) (.conjLeft (.conjRight eq))).give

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
