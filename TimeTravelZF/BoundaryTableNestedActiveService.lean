import TimeTravelZF.BoundaryTableNestedRecordRun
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

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)

/-- The image need not agree with the original coordinates on the new
board. Reflexivity is needed only at the transported coordinates. -/
def caller (ok : Proof Δ (ByTable.holds N table s log f x t r w (translated k v (Env.obj w))))
    (fit : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f)) :
    Proof Δ (ByTable.caller N table s log f x t r w (translated k v (Env.obj w))
      f (Nested.Right.moved k v w) (Env.obj (Nested.Right.moved k v w))) := by
  let m := translated k v (Env.obj w)
  have ready := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ok)))
  have rows : Proof Δ (Rows.done s m m m) := by
    refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
    exact Rows.encode (ObjectWalk.Mixed.reflexive (PRA.under _ ready) assumeEq)
  have mask := (Proof.conjRight ready).eqTrans (DiagonalRead.canonical _)
  have cmp := DiagonalRead.recover rows (Pass.bindings mask mask (DiagonalRead.read fit))
  have fields := Nested.Right.projections (Δ := Δ) k v w
  have eq := Proof.conjLeft fields
  have num := Cert.Vault.Frozen.codeEq (Proof.conjRight fields).symmEq (Proof.refl f)
  exact .conjIntro ok (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro num
    (.conjIntro (Pass.bindings (.refl _) eq (.conjLeft cmp))
      (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) eq (.refl _)) (.conjRight cmp)))))

def cert (k : Nat) (v q t r w f u l A B c C D : Term n) :=
  TreeScan.node (Cert.header (Exit.neg f) (Copy.payload k v t) (Nested.Right.moved k v w)
    (renew k v q t r (Env.obj w) u l A B c C D)) .zero .zero

def recover (ok : Proof Δ (TableCopy.copied k N dst v q table log f t r w (Env.obj w) u l A B c C D))
    (fit : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (pin : Proof Δ (.eq (Command.pointer u) .zero))
    (paid : Proof Δ (Internal.lower (remaining c q) (.unary .succ (required f)))) :
    Proof Δ (archived k N table dst.log dst.board log (size log) (Nested.Right.moved k v w) (Exit.neg f)
      (Copy.payload k v t) (cert k v q t r w f u l A B c C D)) := by
  have data := Proof.conjLeft ok
  have ref := Proof.conjRight data
  have src := Proof.conjLeft (Proof.conjRight ref)
  have pay := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode src.symmEq))) paid
  exact Nested.leaf (caller data fit) (.conjIntro (.conjLeft (.conjLeft ref))
    (.conjIntro clock (.conjIntro (.conjRight ok) (.conjIntro (freePin _ pin) pay))))

def pin (k : Nat) (N p : Term n) (h : Proof Δ (.eq (Command.pointer b) .zero)) :
    Proof Δ (.eq (Command.pointer (Series.body k N p (debit b) .zero 1)) .zero) :=
  (rightField (Merge.batchPaid k N p (fst b) (parts b) (companions b) (charge b)
    (Command.pointer b) .zero 1)).eqTrans h

end Active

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
