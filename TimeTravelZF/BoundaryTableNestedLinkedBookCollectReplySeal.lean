import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyDraw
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

def rightTape (k : Nat) (tape b w x c : Term n) (F : Term n) :=
  written k tape b (lhs x) (Facts.pt w .zero) (Env.extended false w (lhs x)) (insMatrix F)
    (lhs (rhs (rhs x))) (lhs (rhs (lhs c)))

def second (d e : Term n) (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    let more := rightTape k tape b w x c F
    Proof Δ (.conj (rightData k (snoc labels .zero) more N (savedPage p b)
      (afterBirth k N p b d (tag .zero .one e)) table log key F xs w x c)
      (.conj (boundedEdge (snapshot k p b) (lhs x) (Facts.pt w .zero))
        (Seal.ticket more (size more) (size p)
          (Seal.payload (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c)))))))) := by
  have len := Proof.conjLeft h
  have size₀ := Proof.conjLeft (Proof.conjRight h)
  have pos := Proof.conjRight (Proof.conjRight h)
  have boards := Proof.conjLeft (Proof.conjRight pos)
  have old := Proof.conjRight (Proof.conjRight pos)
  have atKey := Proof.conjRight (Proof.conjRight old)
  have env := Proof.conjRight (Proof.conjRight atKey)
  have nums := Proof.conjRight (Proof.conjRight env)
  have sync := syncSaved len (Proof.conjLeft pos) (Proof.conjLeft boards)
  have result := issueRight .zero h
  have bank := Proof.conjRight result
  have saved := Proof.conjRight (Proof.conjRight bank)
  refine .conjIntro ?_ (.conjIntro (.conjLeft (.conjRight (.conjLeft result)))
    (Seal.reticket size₀ (.refl _) (.conjRight saved)))
  refine .conjIntro ((Travel.Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Target.appendSize p b).symmEq))
    (.conjIntro (.conjLeft saved)
      (.conjIntro (Clocked.appended _ _) (.conjIntro (Identity.append _ _ _ _ _ boards)
        (.conjIntro (.conjLeft bank) (.conjIntro (.conjLeft (.conjRight bank)) ?_)))))
  exact .conjIntro (Preserve.dotSlot _ _ _ _ _ (.conjLeft atKey))
    (.conjIntro (Travel.Birth.keep _ (.conjLeft (.conjRight atKey))) (.conjIntro (.conjLeft env)
      (.conjIntro (.conjLeft (.conjRight env)) (.conjIntro (.conjLeft nums)
        (draw d .zero .one e .zero _ sync (.conjRight nums))))))

def pairTape (k : Nat) (N p b tape w x c F : Term n) :=
  rightTape k (snoc tape .zero) (Series.body k N p b .zero 1) w x c F

def pairResult (k : Nat) (labels tape N p b table log key F xs w x c : Term n) :=
  let more := pairTape k N p b tape w x c F
  let next := snoc (snoc labels .zero) .zero
  let P := Series.logAt k N p b .zero 2
  let B := Series.body k N p b .zero 2
  let u := lhs x
  let j := Facts.pt w .zero
  let proof := pairProof k N p b u j (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  Formula.conj (rightData k next more N P B table log key F xs w x c)
    (.conj (rightAnswer k N table P B log next w F x c)
      (Seal.check (pairBoard k N p b) more (size more) u j proof))

set_option maxHeartbeats 1200000 in
def runPair (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (pairResult k labels tape N p b table log key F xs w x c) := by
  have mid := first (Series.flag 0) (.binary (Machine.upperEdges k) b .zero) h
  have out := second (Series.flag 1) (.binary (Machine.upperEdges k) (Series.body k N p b .zero 1) .zero) mid
  have final₀ := Proof.conjLeft out
  have old := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight final₀)))
  have env := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have tree := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight env)))
  exact .conjIntro final₀ (.conjIntro (SetReply.right tree)
    (sealPair (.conjLeft (.conjRight out)) (.conjRight (.conjRight out))))

def pairLaw (k : Nat) (labels tape N p b table log key F xs w x c : Term n) :=
  Formula.imp (rightData k labels tape N p b table log key F xs w x c)
    (pairResult k labels tape N p b table log key F xs w x c)

def runPairInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (pairLaw k (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (runPair (.logical (.premise .zero)))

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
