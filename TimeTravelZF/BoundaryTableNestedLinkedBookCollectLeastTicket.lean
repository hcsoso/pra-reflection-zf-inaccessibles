import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastGate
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
namespace Least
namespace Initial
open Ledger.Minimum (question savedFrame)
open Reindex

def memo (k : Nat) (N x z u a d y xs : Term n) :=
  let key := Birth.roof a N (Grid.indices x)
  let marker := Birth.roof d N (Grid.indices z)
  Annotation.encode x z x key marker (Prefix.Check.body k u) key .zero .zero y xs

def newLog (k : Nat) (N x z u a d log y xs f ctx : Term n) :=
  OrdinaryCall.append log (memo k N x z u a d y xs) (reference log f ctx .zero .zero)

def token (x z y xs : Term n) := Travel.denial x z (dest .zero .zero y) xs

def cert (k : Nat) (N x z u a d log y xs f ctx : Term n) :=
  let t := memo k N x z u a d y xs
  let r := reference log f ctx .zero .zero
  let ptr := Nested.record (packet t r (Env.obj y)) u .zero a d N (Grid.indices x) (Grid.indices z)
  TreeScan.node (Cert.header (Exit.neg f) (token x z y xs) y ptr) .zero .zero

def ticket (table log y xs ctx : Term n)
    (link : ChoiceBatch.Link Δ k N p b x z u x .zero a d N (Grid.indices x) (Grid.indices z))
    (len : Proof Δ (.eq (width k u) (.unary .succ x)))
    (step : Proof Δ (.eq z (.unary .succ x)))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k p b)))
    (env : Proof Δ (Env.live x (Env.obj y)))
    (funds : Proof Δ (Internal.lower N (required f))) :
    let t := memo k N x z u a d y xs
    let r := reference log f ctx .zero .zero
    let next := newLog k N x z u a d log y xs f ctx
    Proof Δ (ByTable.holds N table (snapshot k p b) next f (token x z y xs) t r y (Env.obj y)) := by
  have hist := (mapOne Lists.indices step).eqTrans (Travel.Birth.rangeNext _)
  have live := Birth.liveAt link (.refl _) hist funds
  have page := (pageSize (k := k) (u := u) (past := Prefix.Check.body k u) (pairFields.left _ _)).eqTrans len
  have value := TableCopy.construct (p := table) (idxPC := .zero) (l := .zero) y xs
    (.conjIntro page
      (.conjIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl .zero)))) live))
  have room := withinPrev (Prefix.Check.live (archive k p) link.bound)
  have objects := OrdinaryCall.rows (Birth.historyEq a N (Grid.indices x)) (Birth.historyEq a N (Grid.indices x))
    page room diag env
  exact .conjIntro value (.conjIntro (atEnd _ _ _ _ _ _)
    (.conjIntro (sourceEq _ _ _ _ _) (.conjIntro
      (.conjRight (Support.Check.header _ _ _ _ _ _ _ _ _ _ _))
      (.conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ objects) (.refl _)))))

def callable (table log y xs ctx : Term n)
    (link : ChoiceBatch.Link Δ k N p b x z u x .zero a d N (Grid.indices x) (Grid.indices z))
    (len : Proof Δ (.eq (width k u) (.unary .succ x)))
    (step : Proof Δ (.eq z (.unary .succ x)))
    (clock : Proof Δ (.eq d (.unary .succ a)))
    (free : Proof Δ (.eq (Command.pointer u) .zero))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k p b)))
    (env : Proof Δ (Env.live x (Env.obj y)))
    (fit : Proof Δ (DiagonalRead.accepts (size (Env.obj y)) f))
    (funds : Proof Δ (Internal.lower N (.unary .succ (required f)))) :
    let next := newLog k N x z u a d log y xs f ctx
    Proof Δ (archived k N table p b next (size next) y (Exit.neg f)
      (token x z y xs) (cert k N x z u a d log y xs f ctx)) := by
  have data := ticket table log y xs ctx link len step diag env (withinPrev funds)
  have eq := sourceEq (Δ := Δ) log f ctx .zero .zero
  have pay := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode eq.symmEq))) funds
  exact Nested.leaf (ByTable.atBirth data fit) (.conjIntro (Fresh.referenceBound _ _ _ _ _ _)
    (.conjIntro clock (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ link)
      (.conjIntro (Nested.freePin _ free) pay))))

end Initial
end Least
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
