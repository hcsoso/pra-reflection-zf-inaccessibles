import TimeTravelZF.BoundaryTableNestedBankSpanSplit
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
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace BankTrace

namespace Span

def property (k : Nat) (b y : Term n) := Formula.imp (marked k b y) (support k b y)
def schema (k : Nat) : Formula 2 := property k (.var 1) (.var 0)
theorem free (k : Nat) : QuantifierFree (schema k) :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
      (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))))))

theorem inst (k : Nat) (b y : Term n) : (schema k).subst (Path.binaryArgs y b) = property k b y := by
  simp only [schema,property,Formula.subst,substMarked,support,link,below,Internal.lower,
    inBoard,width,Identity.atDot,Identity.project,Identity.label,Identity.fixed,down,mem,
    pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,numberSubst,Term.subst]
  all_goals rfl

def checker (k : Nat) := Inputs.Test.code (schema k)
def board (k : Nat) (b : Term n) := Inputs.passes (checker k) (width k b) b

def read (ok : Proof Δ (board k b)) (hit : Proof Δ (marked k b y)) :
    Proof Δ (support k b y) := by
  have h := Inputs.read ok (Proof.conjLeft hit)
  have p : Proof Δ (property k b y) := by
    rw [← inst]
    exact (Inputs.Test.correct _ (free k)).take h
  exact .impElim p hit

def build (f : ∀ {A₁ A₂ : Formula n} {y : Term n},
    Proof (A₂ :: A₁ :: Δ) (marked k b y) → Proof (A₂ :: A₁ :: Δ) (support k b y)) :
    Proof Δ (board k b) := by
  let j := Inputs.witness (checker k) (width k b) b
  let A₁ := inBoard k b j
  have h : Proof (A₁ :: Δ) (property k b j) :=
    .impIntro (f (.logical (.premise .zero)))
  rw [← inst] at h
  exact Inputs.certify (.impIntro ((Inputs.Test.correct _ (free k)).give h))

def paste (q : Term n) (saved : Proof Δ (board k u)) (old : Proof Δ (board k b)) :
    Proof Δ (board k (Merge.output k u b q)) := by
  refine build ?_
  intro A₁ A₂ y hit
  refine casesOf (Internal.compare y (width k u)) ?_ ?_
  · have h := PRA.under (Internal.lower y (width k u)) hit
    have pre := fromRight assumeEq h
    have prior := read (PRA.under _ (PRA.under A₂ (PRA.under A₁ old))) pre
    exact (copy u q (unpack prior)).recover (Proof.conjRight (source (Proof.conjLeft h) assumeEq)).symmEq
  · have h := PRA.under (upper y (width k u)) hit
    have pre := fromLeft (PairRange.strictBound assumeEq) h
    have prior := read (PRA.under _ (PRA.under A₂ (PRA.under A₁ saved))) pre
    exact (keep b q (unpack prior)).pack

def pasteInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.imp (board k (.var 2)) (.imp (board k (.var 1))
      (board k (Merge.output k (.var 2) (.var 1) (.var 0)))))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (.impIntro
    (paste _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

end Span

end BankTrace

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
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
