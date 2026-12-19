import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossDenial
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
namespace Answer
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)

def bothMatches (k : Nat) (pol : Program 3) (a i args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let src := Batch.Mixed.now k pol g (.unary .succ i)
  let t := note (selectedKey args certs f)
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  Formula.conj (relationAt k N src.log src.board t (lhs x) (witnessAt x))
    (denialMatch k N src.log src.board t (lhs x))

def both
    (done : Proof Δ (Driver.completed k policy a i (selectedKey args certs f)))
    (exposed : Proof Δ (opened k policy a i table log labels args certs f)) :
    Proof Δ (bothMatches k policy a i args certs f) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g (.unary .succ i)
  let t := note (selectedKey args certs f)
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  have ready := Proof.conjLeft done
  have old := land (Proof.conjLeft ready) (Proof.conjLeft (Proof.conjRight ready))
  have closed := Proof.conjRight (Proof.conjRight ready)
  have site := Proof.conjRight (Proof.conjRight exposed)
  have edge := retarget (logicalInput t (Proof.conjLeft old)) (Proof.conjLeft (Proof.conjLeft site))
  have liveY : Proof Δ (inBoard k src.board (witnessAt x)) :=
    replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _)
      (Proof.conjLeft (Proof.conjLeft (Proof.conjRight site)))
  exact .conjIntro (alignMatrix old (.conjLeft exposed) (.conjLeft (unpackEdge edge)) liveY)
    (alignDenial old (.conjLeft exposed) closed edge)

def prepared (k : Nat) (pol : Program 3) (a i table log labels L tape args certs f : Term n) :=
  Formula.conj (Driver.completed k pol a i (selectedKey args certs f))
    (.conj (opened k pol a i table log labels args certs f)
      (.conj (bothMatches k pol a i args certs f)
        (realized k pol a i table log L tape args certs f)))

def prepare (L tape : Term n)
    (call : Proof Δ (Call.activeCall k init (Driver.dispatch k) (Driver.tailAt k rest) (Driver.response k) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (five : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 5)))
    (checkedRows : Proof Δ (Check.current k (Driver.policyFor k init rest fallback) a i w args vals certs)) :
    Proof Δ (prepared k (Driver.policyFor k init rest fallback) a i table log labels L tape args certs f) := by
  have done := Driver.run call zero five checkedRows
  have data := recover call zero five
  exact .conjIntro done (.conjIntro data (.conjIntro (both done data) (realize L tape done data)))

def prepareLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels L tape w shelf args vals certs f origin : Term n) :=
  let pol := Driver.policyFor k init rest fallback
  let z := selectedKey args certs f
  Formula.imp (Call.activeCall k init (Driver.dispatch k) (Driver.tailAt k rest) (Driver.response k) fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note z)) .zero)
    (.imp (.eq (Service.mode (note z)) (.numeral 5))
    (.imp (Check.current k pol a i w args vals certs) (prepared k pol a i table log labels L tape args certs f))))

def prepareInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (prepareLaw k init rest fallback scanner (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact prepare (init := init) (rest := rest) (fallback := fallback) (scanner := scanner) _ _
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Answer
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
