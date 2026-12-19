import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterBooks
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
namespace Scan
open Thin.Raise (tailTrees)
def witnessFacts (en : Proof Δ (TreeScan.enabled witnessRule scanner x ctx)) :
    Proof Δ (.conj (.eq x (unaryCell 6 (TreeScan.argument x) ctx (lhs x)))
      (.conj (present ctx (tagTerm 10 (TreeScan.argument x)))
        (TreeScan.provesAt scanner (lhs x) (TreeScan.push (TreeScan.argument x) (imageOf Commute.targetLift ctx))))) := by
  let ys : Fin 2 → Term n := Fin.cases (TreeScan.argument x) (Fin.cases ctx Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) ys) (TreeScan.argument x)) := .equation (.proj 0 ys)
  have t : Proof Δ (.eq (.app (.proj 1) ys) ctx) := .equation (.proj 1 ys)
  exact unaryElim (j := 6) (principal := Lowering.fixed 10 (.proj 0)) (child := witnessChild) en
    (TreeScan.fixedEq 10 h) (binaryComp .nodeCode _ _ ys h (unaryComp (imageP Commute.targetLift) _ ys t))

def childAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let d := TreeScan.argument x
  let y := Thin.Raise.witness ctx xs d
  live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner a (.unary .succ i)
    table pc (lhs x) log (padLabels labels 2) (Env.extended false w (lhs y)) shelf
    (TreeScan.push d (imageOf Commute.targetLift ctx)) (TreeScan.push (rhs y) xs)
    (TreeScan.push (lhs (Thin.Raise.witness ctx cs d)) (tailTrees w (lhs y) ctx xs cs))
    (.unary Schedule.selectCode (Thin.Raise.next pc x w ctx xs cs log shelf))

def stepWitness {next : Term n}
    (old : Proof Δ (live k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (enabled : Proof Δ (TreeScan.enabled witnessRule scanner x ctx)) :
    Proof Δ (childAt k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have facts := witnessFacts enabled
  have shape := Proof.conjLeft facts
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight facts))
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have pass := WidthScan.witnessPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  let z := lhs (Thin.Raise.witness ctx xs (TreeScan.argument x))
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w z))).eqTrans (sizeCons _ _)
  have out := Unary.advance old (Thin.Raise.command _ _ _ _ _ _ shape)
  have pulse := Proof.conjLeft out
  have rows := Proof.conjRight out
  have opened := Thin.Raise.openWitness (Proof.conjLeft rows) hit
  have localChild := Unary.descendWith (W := Env.extended false w z) site shape (Proof.conjLeft pulse)
    (fun env => Env.objectLive env (.conjLeft opened))
    (WidthScan.change (.refl _) len.symmEq pass) (.conjRight (.conjRight facts))
  have saved := Proof.conjRight pulse
  exact .conjIntro (.conjIntro (.conjLeft saved) (.conjIntro localChild
    (.conjIntro (.conjRight opened) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjLeft (.conjRight saved)) (.conjIntro
      (Unary.openChecks (.conjLeft rows) (.conjRight rows) hit)
      (.conjRight (.conjRight saved))))


def witness
    (old : Proof Δ (Replay.active k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt fallback))
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (Unary.emitAt rest)
      (Shared.update k (Unary.decideAt fallback))) a i table log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (TreeScan.enabled witnessRule scanner x ctx)) :
    let t := openedBinder i tape pc x log labels w shelf ctx xs cs
    Proof Δ (Branch.state k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt fallback))
      scanner a (fst t) table (fst (snd t)) (snd (snd t))) := by
  have ready := Replay.recover old
  have shape := Proof.conjLeft (witnessFacts ok)
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight (witnessFacts ok)))
  have child := stepWitness (.conjLeft ready) ok
  have pulse := Unary.advance (Proof.conjLeft ready) (Thin.Raise.command _ _ _ _ _ _ shape)
  have guard := guardWitness (.conjLeft (.conjRight pulse)) (carry old (.conjLeft (.conjLeft pulse)) safe) hit
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have out := Replay.enter child (ArithmeticReturn.openWitness rows (.conjRight ready) hit)
  have top := Proof.refl (Δ := Δ) (openedBinder i tape pc x log labels w shelf ctx xs cs)
  exact Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write (rightField (rightField top)) out guard)




def witnessStep (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (ok : Proof Δ (ruleAt witnessRule scanner u)) :
    Proof Δ (advanced k init rest fallback scanner a table u (binderRows u)) := by
  have top := Proof.refl (Δ := Δ) (binderRows u)
  refine .conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinSelf _))
  exact witness (.conjLeft old) (.conjRight old) ok


def witnessSteps (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Steps k init rest fallback scanner (ruleGate witnessRule scanner) binderCode := by
  intro m Γ a table j t old _ hit
  exact transport (binderEq a j t) (witnessStep old ((detect witnessRule scanner t).take hit))


def binder : Handler k init rest fallback scanner :=
  ⟨ruleGate witnessRule scanner, binderCode, witnessSteps k init rest fallback scanner⟩

end Scan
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
