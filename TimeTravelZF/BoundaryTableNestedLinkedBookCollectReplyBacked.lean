import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyDeliver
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

def before (k : Nat) (policy : Program 3) (a i table log labels tape args certs f : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  Formula.conj (Credit.funded log)
    (.conj (.eq (size tape) (size src.log))
      (.conj (Bank.valid k labels tape (header g).budget src.log table log)
        (.conj (Seal.Match.valid labels tape (header g).budget)
          (MobilePair.Tree.ok k labels tape (size tape) (snapshot k src.log src.board)
            (Inputs.pick args certs f)))))

def after (k : Nat) (policy : Program 3) (a i table log labels tape args certs f : Term n) :=
  let g := SourceBudget.input k a
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  Formula.conj (Credit.funded log)
    (.conj (.eq (size tape) (size dst.log))
      (.conj (Bank.valid k labels tape (header g).budget dst.log table log)
        (.conj (Seal.Match.valid labels tape (header g).budget)
          (delivered k (header g).budget table log (size log) labels tape (size tape) args certs f dst))))

def weaken (h : Proof Δ (after k policy a i table log labels tape args certs f)) :
    Proof Δ (backed k policy a i table log labels tape args certs f) := by
  have data := Proof.conjRight (Proof.conjRight h)
  have result := Proof.conjRight (Proof.conjRight data)
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (Bank.weaken (.conjLeft data)) (.conjIntro (.conjLeft (.conjRight data))
      (Weaken.extract (.conjLeft result) (.conjRight result)))))

def arrive (call : Proof Δ (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (history : Proof Δ (before k (Block.policyAt k init (Service.emitAt k (Call.requestAt k other rest))
      (Service.update k (Call.responseAt k alternate fallback))) a i table log labels tape args certs f)) :
    Proof Δ (after k (Block.policyAt k init (Service.emitAt k (Call.requestAt k other rest))
      (Service.update k (Call.responseAt k alternate fallback))) a i table log labels tape args certs f) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k (Call.requestAt k other rest))
    (Service.update k (Call.responseAt k alternate fallback))
  have ins := Proof.conjLeft call
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight call))
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have landed := Proof.conjLeft pending
  have link := Proof.conjLeft landed
  have page := Proof.conjLeft (Proof.conjRight (Proof.conjRight link))
  have matched := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  have ready := Proof.conjLeft ins
  have chk := Proof.conjLeft (Proof.conjRight ready)
  have hits := Proof.conjRight (Proof.conjRight ins)
  have book := Proof.conjRight (Proof.conjRight history)
  have carry := Proof.conjRight book
  refine .conjIntro (.conjLeft history) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight history)).eqTrans (mapOne Lists.size page.symmEq))
    (.conjIntro ?_ (.conjIntro (.conjLeft carry) ?_)))
  · exact Seal.WidthCheck.reindex (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode page (.refl _)))) (.refl _) (.conjLeft book)
  · exact deliver (g := g) (policy := pol) (i := i) (.conjLeft ready)
      (.conjIntro (TreeCheck.select (.conjRight chk) (.conjRight hits)) (.conjRight carry))
      (.conjLeft hits) (.conjRight hits) link matched

def law (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let pol := Block.policyAt k init (Service.emitAt k (Call.requestAt k other rest))
    (Service.update k (Call.responseAt k alternate fallback))
  Formula.imp (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (before k pol a i table log labels tape args certs f)
        (after k pol a i table log labels tape args certs f)))

def arriveInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact arrive (w := .var 6) (vals := .var 3) (origin := .var 0) (scanner := scanner) (shelf := .var 5)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def landLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let reply := LaunchPair.next k alternate
  let pol := dispatchPolicy k init other rest reply fallback
  Formula.imp (Call.activeCall k init (route other) rest reply fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4))
        (.imp (before k pol a i table log labels tape args certs f)
          (LaunchPair.landed k init other rest alternate fallback scanner a i table log labels shelf args certs f origin))))

set_option maxHeartbeats 1800000 in
def landInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (landLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact LaunchPair.land (w := .var 6) (vals := .var 3) (tape := .var 7)
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (weaken (arrive (w := .var 6) (vals := .var 3) (origin := .var 0) (scanner := scanner) (shelf := .var 5)
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise .zero))))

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
