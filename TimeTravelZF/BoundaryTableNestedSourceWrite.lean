import TimeTravelZF.BoundaryTableNestedSourceLog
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
variable {dst : Term n}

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

def change (ej : Proof Δ (.eq j J)) (ef : Proof Δ (.eq f F)) (el : Proof Δ (.eq l L))
    (ew : Proof Δ (.eq w W)) (ec : Proof Δ (.eq ctx C))
    (old : Proof Δ (rule k scanner p j f l w ctx)) :
    Proof Δ (rule k scanner p J F L W C) := by
  rw [← inst] at old ⊢
  exact Annotation.transport (free _ _) (consEq (.refl _) (consEq ej
    (consEq ef (consEq el (consEq ew (consEq ec (fun i => Fin.elim0 i))))))) old

def appendCut (old : Proof Δ (holds k scanner p log))
    (data : Proof Δ (facts k scanner p (width k (debit (here k driver g (.unary .succ i)).board))
      F l w ctx)) :
    Proof Δ (holds k scanner p (extendedLog k driver g i pc F l log w xs ctx ann kids)) := by
  let t := newNote k driver g i pc l w xs
  let r := reference log F ctx ann kids
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have j := Annotation.head start
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  have eq := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  exact write old (change j.symmEq (sourceEq _ _ _ _ _).symmEq
    (Annotation.head frame).symmEq (Annotation.head (Annotation.tail frame)).symmEq
    eq.symmEq (.impIntro (PRA.under _ data)))

def commit (args : Proof Δ (startState k one init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf))
    (old : Proof Δ (holds k scanner p log)) :
    let driver := run one k init rest decide
    let g := SourceBudget.input k p
    Proof Δ (holds k scanner p (extendedLog k driver g i pc (TreeScan.argument x) (lhs x)
      log w xs ctx ann kids)) := by
  have endState := execute args
  have frozen := Proof.conjRight (Proof.conjRight (Proof.conjRight endState))
  have enabled := Proof.conjRight args
  have start := launch (Proof.conjLeft args) (.conjLeft enabled) (.conjRight enabled)
  have now := Proof.conjLeft (recoverCurrent (Proof.conjLeft start))
  have traceAt := trace (Proof.conjLeft (Proof.conjRight start))
  have budget := Proof.conjRight (Proof.conjRight (Proof.conjRight start))
  have eq := progressWidth now (.conjLeft traceAt) (.conjLeft budget)
  have env := Proof.conjLeft (Proof.conjRight (Proof.conjRight budget))
  exact appendCut old (.conjIntro (.conjLeft frozen) (.conjIntro (.conjLeft (.conjRight frozen))
    (.conjIntro (.conjRight (.conjRight frozen)) (replaceBound eq.symmEq (.refl _) (withinNext env)))))

def service (old : Proof Δ (holds k scanner p log))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (holds k scanner p (Travel.snoc log (Links.target t r))) := by
  refine write old (.impIntro ?_)
  have nope : Proof (nonzeroTerm (Annotation.left t) :: Δ) .falsum :=
    .impElim (.logical (.premise .zero)) (PRA.under _ zero)
  exact .absurd nope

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
