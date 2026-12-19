import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossTree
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

namespace Cross
namespace Check
open Replay
open Replay.SetReply.Ticket.MobilePair.Left (policyAt)
variable {args vals certs origin : Term n} {other alternate : Program 3}

def current (k : Nat) (pol : Program 3) (a i w args vals certs : Term n) :=
  let src := Batch.Mixed.now k pol (SourceBudget.input k a) i
  rows k (snapshot k src.log src.board) w args vals certs

def ready (k : Nat) (pol : Program 3) (a i z : Term n) :=
  let g := SourceBudget.input k a
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  Formula.conj (Selected.linked k pol g i z)
    (.conj (reserved k (header g).budget z)
      (Ledger.Floyd.boardClosed (snapshot k dst.log dst.board)))

def authorize
    (call : Proof Δ (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (five : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 5)))
    (checkedRows : Proof Δ (current k (policyAt k init other rest alternate fallback) a i w args vals certs)) :
    Proof Δ (ready k (policyAt k init other rest alternate fallback) a i (selectedKey args certs f)) := by
  have inputs := Proof.conjLeft call
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight inputs))
  have link := Proof.conjLeft (Selected.funds (Proof.conjLeft (Proof.conjLeft inputs)) hit)
  have old := recover link zero five (select checkedRows hit)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight call))
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have landed := Proof.conjLeft pending
  have matched := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  exact .conjIntro (.conjLeft landed) (.conjIntro old (.conjLeft matched))

def callLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let pol := policyAt k init other rest alternate fallback
  let z := selectedKey args certs f
  let g := SourceBudget.input k a
  Formula.imp (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note z)) .zero)
    (.imp (.eq (Service.mode (note z)) (.numeral 5))
    (.imp (current k pol a i w args vals certs)
      (.conj (ready k pol a i z)
        (.imp (route k pol g (.unary .succ i) (selectedFrame z) .one)
          (result k pol g (.unary .succ i) (selectedFrame z) .one))))))

def finishCall (ok : Proof Δ (ready k policy a i z)) :
    let g := SourceBudget.input k a
    Proof Δ (.conj (ready k policy a i z)
      (.imp (route k policy g (.unary .succ i) (selectedFrame z) .one)
        (result k policy g (.unary .succ i) (selectedFrame z) .one))) :=
  .conjIntro ok (.impIntro (afterLink (PRA.under _ (.conjLeft ok))
    (PRA.under _ (.conjLeft (.conjRight ok))) (.logical (.premise .zero))))

def callInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (callLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact finishCall (authorize (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

end Check
end Cross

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
