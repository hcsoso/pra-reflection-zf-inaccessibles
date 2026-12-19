import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyAppend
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

def written (k : Nat) (tape b i j w f x c : Term n) :=
  snoc tape (Seal.record (size tape) (Seal.payload i j (pair x c)) (Seal.Records.body (Prefix.Check.body k b) w f c))

def issued (k : Nat) (labels tape N p b table log l i j w f x c : Term n) :=
  let out := written k tape b i j w f x c
  Formula.conj (valid k (snoc labels l) out N (savedPage p b) table log)
    (.conj (Seal.Match.valid (snoc labels l) out N)
      (.conj (.eq (size out) (size (savedPage p b)))
        (Seal.ticket out (size out) (size tape) (Seal.payload i j (pair x c)))))

def ready (k : Nat) (labels tape N p b table log i j w f x c : Term n) :=
  Formula.conj (.eq (size labels) (size p)) (.conj (.eq (size tape) (size p))
    (.conj (Inputs.inRange p .zero) (.conj (Identity.state k p b)
      (.conj (valid k labels tape N p table log) (.conj (Seal.Match.valid labels tape N)
        (.conj (Seal.Match.atPage labels N (Prefix.Check.body k b) i j w f)
          (.conj (certified k N table p b log labels w f x c)
            (Seal.Tree.ok labels tape (size tape) (snapshot k p b) c))))))))

set_option maxHeartbeats 1000000 in
def issue (l : Term n) (h : Proof Δ (ready k labels tape N p b table log i j w f x c)) :
    Proof Δ (issued k labels tape N p b table log l i j w f x c) := by
  let body := Seal.Records.body (Prefix.Check.body k b) w f c
  let z := Seal.record (size tape) (Seal.payload i j (pair x c)) body
  have len := Proof.conjLeft h
  have size₀ := Proof.conjLeft (Proof.conjRight h)
  have data := Proof.conjRight (Proof.conjRight h)
  have pos := Proof.conjLeft data
  have state := Proof.conjLeft (Proof.conjRight data)
  have old := Proof.conjRight (Proof.conjRight data)
  have rest := Proof.conjRight (Proof.conjRight old)
  have sync := syncSaved len pos (Proof.conjLeft state)
  have saved := grow b (extendOne labels l) (extendOne tape z) sync (Proof.conjRight rest)
  have raw := (mapTwo Lists.lookup (.refl _) size₀).eqTrans (Series.pageLast p b)
  have page := (mapTwo Lists.lookup (pairFields.left _ _).symmEq (.refl _)).eqTrans (Supply.pageSlot k b raw)
  have tick : Proof Δ (atTick k (snoc labels l) (snoc tape z) N (savedPage p b) table log
      (size tape) (Prefix.Check.body k b) w f x c) :=
    .conjIntro page (shift (Inputs.value raw) saved)
  have len₁ := Travel.Birth.length (Δ := Δ) tape z
  refine .conjIntro (append (extendOne labels l) len pos (.conjRight state) (.conjLeft old) (store tick))
    (.conjIntro ?_ (.conjIntro (len₁.eqTrans ((mapOne .succ size₀).eqTrans (Target.appendSize p b).symmEq)) ?_))
  · exact Entries.append (Seal.Match.move (fun hit => Travel.Birth.keep l hit) (.conjLeft (.conjRight old)))
      (Seal.Match.encode (Seal.Match.store (Seal.Match.extend (fun hit => Travel.Birth.keep l hit) (.conjLeft rest))))
  · exact Seal.issue (replaceBound len₁.symmEq (.refl _) (withinSelf _)) (Travel.Birth.last tape z)

def issueLaw (k : Nat) (labels tape N p b table log l i j w f x c : Term n) :=
  Formula.imp (ready k labels tape N p b table log i j w f x c)
    (issued k labels tape N p b table log l i j w f x c)

def issueInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (issueLaw k (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (issue _ (.logical (.premise .zero)))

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
