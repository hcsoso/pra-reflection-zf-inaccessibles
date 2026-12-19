import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRenewPick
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

namespace Bind

def successor (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let N := (header g).budget
  let reply := LaunchPair.next k alternate
  let pol := dispatchPolicy k init other rest reply fallback
  let src := Batch.Mixed.now k pol g j
  let w := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  let m := pairProof k N src.log (debit src.board) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let v := Env.extended false w (lhs x)
  let pos := Depth.atom v literalCode m
  let F := bodyOf (Annotation.frame (note (selectedKey args certs f)))
  let more := pairTape k N src.log (debit src.board) tape w x c F
  Formula.conj (LaunchPair.landed k init other rest alternate fallback scanner a i table log labels shelf args certs f origin)
    (before k pol a (.unary .succ j) table log (newLabels labels) more
      (Service.Least.two literalCode (Exit.neg literalCode))
      (Service.Least.two pos (rhs (rhs (lhs c)))) literalCode)

set_option maxHeartbeats 3200000 in
def sustain
    (call : Proof Δ (Call.activeCall k init (route other) rest (LaunchPair.next k alternate) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4)))
    (history : Proof Δ (before k (dispatchPolicy k init other rest (LaunchPair.next k alternate) fallback)
      a i table log labels tape args certs f)) :
    Proof Δ (successor k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let N := (header g).budget
  let pol := dispatchPolicy k init other rest (LaunchPair.next k alternate) fallback
  let src := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  have carried := arrive call zero history
  have weak := weaken carried
  have adv := send call zero test weak
  refine .conjIntro (LaunchPair.land call zero test weak) (.conjIntro (.conjLeft history) ?_)
  have ins := Proof.conjLeft call
  have rows := Proof.conjLeft (Proof.conjLeft ins)
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have raw := Nested.denial (Proof.conjLeft (Shelf.select rows deny))
  have data := Proof.conjRight (Proof.conjRight call)
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight data)) zero)
  have link := Proof.conjLeft (Proof.conjLeft pending)
  have records := Proof.conjLeft (Proof.conjRight (Proof.conjLeft pending))
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft records)))
  have routes := Proof.conjRight (Proof.conjRight pending)
  have safe := modeFour (Proof.conjLeft routes) test
  have point := restorePoint raw link safe
  have reply := Proof.conjRight routes
  have tree := SetReply.receive (Proof.conjLeft reply) (Proof.conjLeft data)
  have book := Proof.conjRight (Proof.conjRight carried)
  have start : Proof Δ (Bank.incoming k labels tape N src.log src.board table log z
      (ProofTree.Move.proofAt (liveTree k N args certs f)) (returnedTree k N args certs f)) :=
    .conjIntro len (.conjIntro (.conjLeft (.conjRight carried))
      (.conjIntro (.conjLeft book) (.conjIntro (.conjLeft (.conjRight book))
        (.conjIntro safe (.conjIntro point (.conjIntro tree (.conjRight (.conjRight (.conjRight book)))))))))
  have old := Bank.prepare start
  have pass := Proof.conjLeft link
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have eq := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft adv)))
  exact Bank.renew (key := Exit.key (Annotation.frame (note z))) (xs := argsOf (Annotation.frame (note z)))
    (.conjLeft eq) (.conjLeft (.conjRight eq))
    (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      (.conjIntro (Clocked.reached pass) (.conjIntro state (.conjRight (.conjRight old))))))

def sustainLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let reply := LaunchPair.next k alternate
  let pol := dispatchPolicy k init other rest reply fallback
  Formula.imp (Call.activeCall k init (route other) rest reply fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4))
        (.imp (before k pol a i table log labels tape args certs f)
          (successor k init other rest alternate fallback scanner a i table log labels tape shelf args certs f origin))))

set_option maxHeartbeats 1800000 in
def sustainInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (sustainLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact sustain (w := .var 6) (vals := .var 3)
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Bind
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
