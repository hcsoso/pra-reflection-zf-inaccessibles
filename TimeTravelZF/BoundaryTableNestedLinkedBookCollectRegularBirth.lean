import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularRun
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


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Service
namespace Regular
variable {args vals certs : Term n}

def kind (reg : Proof Δ (Transfer.Dest.regular t r)) :
    Proof Δ (.eq (fst (Annotation.frame t)) .one) :=
  (mapOne .leftCode (Proof.conjLeft (Proof.conjRight reg))).eqTrans (pairFields.left _ _)

def acceptPin (u : Term n) (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (reg : Proof Δ (Transfer.Dest.regular t r)) :
    Proof Δ (pinRule t u) :=
  .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ (.conjIntro zero (kind reg)))))

def acceptPinInPRA : Proof (n := 0) []
    (.all (.all (.all (.imp (.eq (Annotation.left (.var 2)) .zero)
      (.imp (Transfer.Dest.regular (.var 2) (.var 1)) (pinRule (.var 2) (.var 0))))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (.impIntro
    (acceptPin (r := .var 1) _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

def clear (pin : Proof Δ (pinRule t u)) (other : Proof Δ (Formula.eq (mode t) .one).neg) :
    Proof Δ (.eq (Command.pointer u) .zero) := by
  let A := Formula.conj (.eq (Annotation.left t) .zero) (.eq (fst (Annotation.frame t)) .one)
  have tag : Proof (A :: Δ) (.eq (fst (Annotation.frame t)) .one) := .conjRight (.logical (.premise .zero))
  have e := (mapOne .leftCode ((mapOne .pred tag).eqTrans (predSucc .zero))).eqTrans leftZero
  exact .impElim pin (.impIntro (.impElim (PRA.under _ other) ((small e).eqTrans tag)))

def clearInPRA : Proof (n := 0) [] (.all (.all (.imp (pinRule (.var 1) (.var 0))
    (.imp (Formula.eq (mode (.var 1)) .one).neg (.eq (Command.pointer (.var 0)) .zero))))) :=
  .allIntro (.allIntro (.impIntro (.impIntro
    (clear (t := .var 1) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def freeReturn (rows : Proof Δ (Shelf.valid k (header g).budget table
      (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board log bound w args vals certs))
    (deny : Proof Δ (mem args (Exit.neg f)))
    (step : Proof Δ (Selected.linked k policy g i (selectedKey args certs f)))
    (other : Proof Δ (Formula.eq (mode (note (selectedKey args certs f))) .one).neg) :
    Proof Δ (.eq (Command.pointer (Batch.Mixed.now k policy g (.unary .succ i)).board) .zero) := by
  have old := Proof.conjRight (Shelf.fromContext rows deny)
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have pin := clear (Proof.conjRight (Proof.conjRight info)) other
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  exact (mapOne .rightCode ctl).eqTrans pin

def recover (ok : Proof Δ (TableCopy.copied k N dst v q table log f t r w (Env.obj w) u l A B c C D))
    (fit : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (reg : Proof Δ (Transfer.Dest.regular t r))
    (paid : Proof Δ (Internal.lower (remaining c q) (.unary .succ (required f)))) :
    Proof Δ (archived k N table dst.log dst.board log (size log) (Nested.Right.moved k v w) (Exit.neg f)
      (Copy.payload k v t) (Active.cert k v q t r w f u l A B c C D)) := by
  have data := Proof.conjLeft ok
  have ref := Proof.conjRight data
  have src := Proof.conjLeft (Proof.conjRight ref)
  have pay := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode src.symmEq))) paid
  exact Nested.leaf (Active.caller data fit) (.conjIntro (.conjLeft (.conjLeft ref))
    (.conjIntro clock (.conjIntro (.conjRight ok) (.conjIntro (Nested.Right.copyPin k v q A B c C D (acceptPin u zero reg)) pay))))

end Regular
end Service
end Collection

end Book

end Tail

end Selected

end Source

end Edges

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
