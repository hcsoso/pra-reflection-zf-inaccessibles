import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftDrive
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

open Travel.Funding (required)

def pasteArgs (k : Nat) (src : Row n) (z x : Term n) :=
  Travel.fields (physical k src.board (payer z)) (physical k src.board (marker x))
    (physical k (pastAt k src x) (indexAt x)) (indexAt x) (.unary .succ (payer z))

def matrixAt (z : Term n) := insMatrix (bodyOf (Annotation.frame (note z)))

def paid (x : Term n)
    (safe : Proof Δ (Safe.insertion false N (snapshot k src.log src.board)
      labels (note z) (refAt (fst z))))
    (point : let v := Annotation.frame (note z)
      Proof Δ (Travel.slot (dots (snapshot k src.log src.board)) (rep v)
        (Support.point N (rep v) (Exit.key v) .zero))) :
    Proof Δ (Internal.lower (Merge.cap (pasteArgs k src z x)) (required (Exit.neg (matrixAt z)))) := by
  let v := Annotation.frame (note z)
  have data := Proof.conjRight safe
  have fit := Proof.conjRight (Proof.conjLeft data)
  have fact := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have amount := Proof.conjLeft (Proof.conjRight fact)
  have weight := Support.Check.Origin.Weight.matrix TriggerKeys.keepFirst fit
  have rank := (Denials.negRank (Δ := Δ) (matrixAt z)).eqTrans (mapOne .succ weight.symmEq)
  have need := replaceBound (.refl _) (mapOne .succ (mapOne .succ rank.symmEq)) amount
  have sc := Support.Check.Scope.extract (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight data))))
  have frame := ProofTree.Context.branchEnv (Δ := Δ) (Annotation.counter (note z)) v
  have obj := (Proof.conjLeft frame).eqTrans (PairRange.nonempty (Proof.conjLeft sc)).symmEq
  have pt := (Env.readMap obj .zero).eqTrans (Env.first _ _)
  have credit := Proof.conjRight (Proof.conjRight (pay point))
  have raw := mapOne Machine.Trip.credit (mapTwo getDefault (.refl (fst src.board))
    (mapTwo .sub pt (.refl (.numeral k))))
  have cap : Proof Δ (.eq (Merge.cap (pasteArgs k src z x)) (.unary .pred N)) :=
    mapOne .pred ((mapOne Machine.Trip.credit (pairFields.left _ _)).eqTrans (raw.eqTrans credit))
  exact replaceBound cap.symmEq (.refl _) (prevAllowance need)

def denyFrame (z x : Term n) :=
  Env.extended false (ProofTree.Context.resume (note z)) (lhs x)

def transported (k : Nat) (N table log z x c : Term n) (src dst : Row n) :=
  let u := pastAt k src x
  let q := pasteArgs k src z x
  let tree := Nested.Right.run k u q (rhs (lhs c))
  Nested.Right.ready k N table dst.log dst.board log (size log) u
    (denyFrame z x) (Exit.neg (matrixAt z)) tree

def moveDenial
    (eq : Proof Δ (.eq dst.log src.log))
    (board : Proof Δ (.eq dst.board (destination k src z x).board))
    (fuel : Proof Δ (Internal.lower (Merge.cap (pasteArgs k src z x)) (required (Exit.neg (matrixAt z)))))
    (bank : let v := Annotation.frame (note z)
      Proof Δ (Bank.result k N src.log table src.board log labels tape (size tape)
        (Exit.key v) (bodyOf v) (argsOf v) (ProofTree.Context.resume (note z)) x c)) :
    Proof Δ (transported k N table log z x c src dst) := by
  have answer := Proof.conjLeft bank
  have denial := Proof.conjLeft (Proof.conjRight (Proof.conjRight answer))
  exact Nested.change eq board (Nested.Right.copyTreeInPRA _ _ _ _ _ _ denial fuel)

end Left
end MobilePair
end Ticket
end SetReply
end Replay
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
