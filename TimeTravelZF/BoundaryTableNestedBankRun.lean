import TimeTravelZF.BoundaryTableNestedBankSteps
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
  simp only [claim,atTime,atBoard,substPresent,Generate.decode,Batch.Mixed.now,Batch.Mixed.reg,
    fst,snd,Inputs.passes,Inputs.bad,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def inductionProof (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (claim k policy g i) := by
  let A := claim k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (free _ _) (.imp (.eq _ _) (free _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (progress (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all


def reached (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (SourceBudget.input k a))) :
    Proof Δ (atTime k policy (SourceBudget.input k a) i) :=
  .impElim (.impElim (inductionProof _ _ _ _) (begin _ _ _)) steps

def witness (k : Nat) (pol : Program 3) (a i labels : Term n) :=
  let src := Batch.Mixed.now k pol (SourceBudget.input k a) i
  Ledger.Facts.supply labels (snapshot k src.log src.board) (point k src.board)

/-- Search the current board after each trip. The search need not
choose the same copy as a previous invocation. -/
def available (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k (strategy k init emit decide))
      i (SourceBudget.input k a)))
    (eq : Proof Δ (.eq (tape k init emit decide (SourceBudget.input k a) i) labels)) :
    Proof Δ (witness k (strategy k init emit decide) a i labels) :=
  supply _ (reached steps) (replaceSlot eq.symmEq (permanent _ _ _ _ _ _))

def witnessInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    let pol := strategy k init emit decide
    let g := SourceBudget.input k (.var 1 : Term 2)
    Proof (n := 0) [] (.all (.all (.imp (Inputs.passes (Batch.Mixed.check k pol) (.var 0) g)
      (witness k pol (.var 1) (.var 0) (tape k init emit decide g (.var 0)))))) :=
  .allIntro (.allIntro (.impIntro (available assumeEq (.refl _))))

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
