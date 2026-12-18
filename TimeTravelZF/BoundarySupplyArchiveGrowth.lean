import TimeTravelZF.BoundarySupplyArchiveStep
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Pages
variable {dst : Row n} {idx page : Term n}


def moveSlot (k : Nat) (policy : Program 3) (g : Term n) (eq : Proof Δ (.eq j i))
    (old : Proof Δ (Travel.slot (pages k policy g i) idx page)) :
    Proof Δ (Travel.slot (pages k policy g j) idx page) := by
  have e := mapTwo (stream k policy) eq (.refl g)
  exact (mapTwo Lists.lookup (mapOne .leftCode (mapOne .leftCode (mapOne .leftCode e)))
    (.refl _)).eqTrans old

def law (k : Nat) (policy : Program 3) (g i idx page d : Term n) :=
  let j := Term.binary .add i d
  Formula.imp (Inputs.passes (checkCode k policy) j g)
    (.imp (Travel.slot (pages k policy g i) idx page) (Travel.slot (pages k policy g j) idx page))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3)
    (g i idx page d : Term n) :
    (law k policy g i idx page d).subst σ =
      law k policy (g.subst σ) (i.subst σ) (idx.subst σ) (page.subst σ) (d.subst σ) := by
  simp only [law,Inputs.passes,Inputs.bad,Travel.slot,pages,Generate.decode,Generate.word,fst,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def base (k : Nat) (policy : Program 3) (g i idx page : Term n) :
    Proof Δ (law k policy g i idx page .zero) :=
  .impIntro (.impIntro (moveSlot _ _ _ (addZero _) assumeEq))

def advance (ih : Proof Δ (law k policy g i idx page d)) :
    Proof Δ (law k policy g i idx page (.unary .succ d)) := by
  let A := Inputs.passes (checkCode k policy) (.binary .add i (.unary .succ d)) g
  let B := Travel.slot (pages k policy g i) idx page
  have h : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have eq := addSucc (Δ := B :: A :: Δ) i d
  have ok : Proof (B :: A :: Δ) (Inputs.passes (checkCode k policy) (.unary .succ (.binary .add i d)) g) :=
    (mapTwo (Inputs.check _) eq.symmEq (.refl _)).eqTrans h
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) (Inputs.previous ok)) assumeEq
  exact .impIntro (.impIntro (moveSlot _ _ _ eq (next old ok)))

def inductionLaw (k : Nat) (policy : Program 3) (g i idx page d : Term n) :
    Proof Δ (law k policy g i idx page d) := by
  let A := law k policy (rise g) (rise i) (rise idx) (rise page) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact base _ _ _ _ _ _
    · simp only [A,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim d h

def keep (ok : Proof Δ (Inputs.passes (checkCode k policy) j g))
    (le : Proof Δ (Internal.lower j i))
    (old : Proof Δ (Travel.slot (pages k policy g i) idx page)) :
    Proof Δ (Travel.slot (pages k policy g j) idx page) := by
  have check := (mapTwo (Inputs.check (checkCode k policy)) le (.refl g)).eqTrans ok
  have hit := Proof.impElim (.impElim (inductionLaw k policy g i idx page (.binary .sub j i)) check) old
  exact moveSlot _ _ _ le.symmEq hit

def keepInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all
      (.imp (Inputs.passes (checkCode k policy) (.var 3) (.var 4))
      (.imp (Internal.lower (.var 3) (.var 2))
      (.imp (Travel.slot (pages k policy (.var 4) (.var 2)) (.var 1) (.var 0))
        (Travel.slot (pages k policy (.var 4) (.var 3)) (.var 1) (.var 0)))))))))) :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro
    (.impIntro (.impIntro (.impIntro (keep (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) assumeEq))))))))

end Pages
end Saved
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
