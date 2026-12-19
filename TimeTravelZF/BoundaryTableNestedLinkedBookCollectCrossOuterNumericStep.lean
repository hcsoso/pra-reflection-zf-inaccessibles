import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericResume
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
namespace Vault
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
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
open Forward (issuing tickets respond)
def protect (rows : let src := Batch.Mixed.now k policy (SourceBudget.input k a) i
    Proof Δ (Shelf.valid k (header (SourceBudget.input k a)).budget table src.log src.board log
      (size log) w ctx xs cs))
    (old : Proof Δ (Branch.guards k policy a i table log labels tape w shelf ctx xs cs))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (Branch.guards k policy a i table log labels tape (env w ctx xs d) shelf
      (context Γ d) (values ctx xs d) (trees Γ w ctx xs cs d)) := by
  have p0 := Proof.conjRight old
  have p1 := Proof.conjRight p0
  have p2 := Proof.conjRight p1
  have p3 := Proof.conjRight p2
  have p4 := Proof.conjRight p3
  have p5 := Proof.conjRight p4
  have p6 := Proof.conjRight p5
  exact .conjIntro (.conjLeft old) (
    .conjIntro (.conjLeft p0) (
    .conjIntro (.conjLeft p1) (
    .conjIntro (.conjLeft p2) (
    .conjIntro (.conjLeft p3) (
    .conjIntro (.conjLeft p4) (
    .conjIntro (.conjLeft p5) (openChecked same rows p6 hit)))))))



def destination (Γ : Aux.Ctx) (d i tape pc x log labels w shelf ctx xs cs : Term n) :=
  Branch.pack (.unary .succ i) (padLabels tape 2)
    (pair (padLabels labels 2) (next Γ d pc x w ctx xs cs log shelf))

def selected (Γ : Aux.Ctx) (A : Aux.F) (fallback : Program 3) (pc x w ctx xs cs log shelf : Term n)
    (Δ : List (Formula n)) :=
  ∀ (i v g reg : Term n), Proof Δ (.eq
    (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
    (resume Γ A g v pc x w ctx xs cs log shelf))

def descend (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (Replay.active k init (issuing k (tickets rest)) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (issuing k (tickets rest))
      (respond k fallback)) a i table log labels tape w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (unaryCell 8 (val (form A₀)) ctx (lhs x))))
    (hit : Proof Δ (mem ctx (tagTerm 11 (val (form A₀)))))
    (child : Proof Δ (TreeScan.provesAt scanner (lhs x) (context Γ (val (form A₀)))))
    (route : selected Γ A₀ fallback pc x w ctx xs cs log shelf Δ) :
    let t := destination Γ (val (form A₀)) i tape pc x log labels w shelf ctx xs cs
    Proof Δ (Branch.state k init (issuing k (tickets rest)) (respond k fallback)
      scanner a (fst t) table (fst (snd t)) (snd (snd t))) := by
  let d := val (n := n) (form A₀)
  let z := lhs (pick ctx xs d)
  have ready := Replay.recover old
  have pre := Proof.conjLeft ready
  have r := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft r)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have pulse := Forward.play (.inl rfl) old shape
  have move := Proof.conjLeft pulse
  have rows := Unary.carried move len (.conjLeft (.conjRight (.conjRight r)))
    (.conjLeft (.conjRight (.conjRight pre)))
  have site := Proof.conjLeft (Proof.conjRight r)
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have fit := WidthScan.numberWitnessPart (WidthScan.change shape (.refl _) (.conjLeft (.conjRight frame)))
  have wd := mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) true w z))
  have canonical := shape.eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl _) (Forward.arg shape).symmEq) (.refl _))) (.refl _))
  have localChild := Unary.descendWith (W := env w ctx xs d) site canonical move
    (fun h => Env.numberLive z h) (WidthScan.change (.refl _) wd.symmEq fit) child
  have saved := Proof.conjRight pulse
  have prior := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have out : Proof Δ (Replay.active k init (issuing k (tickets rest)) (respond k fallback)
      scanner a (.unary .succ i) table pc (lhs x) log (padLabels labels 2) (env w ctx xs d)
      shelf (context Γ d) (values ctx xs d) (trees Γ w ctx xs cs d)) :=
    .conjIntro (.conjLeft saved) (.conjIntro localChild
      (.conjIntro (openShelf same (.conjLeft rows) hit)
      (.conjIntro (.conjLeft (.conjRight saved))
      (.conjIntro (openTail same (.conjLeft rows) (.conjRight rows) hit)
      (.conjIntro ((Proof.conjRight (Proof.conjRight saved)).eqTrans (route _ _ _ _))
        (openDeep same prior (.conjRight ready) hit))))))
  have guard := protect (.conjLeft rows) (carry old move safe) same hit
  have top := Proof.refl (Δ := Δ) (destination Γ d i tape pc x log labels w shelf ctx xs cs)
  exact Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write (rightField (rightField top)) out guard)

end Numeric
end Outer
end Vault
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
