import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGenericWitness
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
open Path.Retain
def instFacts (en : Proof Δ (TreeScan.enabled Inst.rule scanner x ctx)) :
    let b := fst (TreeScan.argument x)
    let idx := snd (TreeScan.argument x)
    Proof Δ (.conj (.eq x (unaryCell 7 (pair b idx) ctx (lhs x)))
      (.conj (mem ctx (Exit.neg (tagTerm 10 b)))
        (.conj (mem ctx (Exit.premise (lhs x))) (.eq (Exit.premise (lhs x)) (Inst.result b idx))))) := by
  have opened := Inst.openRule en
  have e := (PairRange.allPairs (Δ := Δ) (TreeScan.argument x)).symmEq
  have ef := (mapTwo Inst.principal e (.refl ctx)).eqTrans (Inst.principalEq _ _ _)
  have ec := (mapTwo Inst.child e (.refl ctx)).eqTrans (Inst.childEq _ _ _)
  have info := unaryElim (j := 7) (principal := Inst.principal) (child := Inst.child)
    (Proof.conjRight opened) ef ec
  have body := Inst.suppliedEq (Proof.conjLeft (TreeScan.recover (Proof.conjRight (Proof.conjRight info))))
  have cell := (Proof.conjLeft info).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl .one)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 7)) e) (.refl ctx))) (.refl _))
  exact .conjIntro cell (.conjIntro (Links.memberBridge (.conjLeft (.conjRight info)))
    (.conjIntro (Links.memberBridge (.conjLeft opened)) body))

def command (pc w xs cs log shelf : Term n)
    (en : Proof Δ (TreeScan.enabled Inst.rule scanner x ctx)) :
    Proof Δ (.eq (.unary selectCode (Decode.branch pc x w ctx xs cs log shelf))
      (Thin.Instance.requestFor pc x w ctx xs cs log shelf)) := by
  let d := TreeScan.argument x
  have shape := Proof.conjLeft (instFacts en)
  have cell : Proof Δ (.eq x (unaryCell 7 d ctx (lhs x))) :=
    shape.eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl .one)
      (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 7)) (PairRange.allPairs d)) (.refl ctx))) (.refl _))
  exact (Schedule.selectEq _ _ _ _ _ _ _ _).eqTrans
    ((Path.no (Thin.miss (j := 3) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (Thin.miss (j := 0) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (Thin.differentUnary (j := 1) (by decide) cell) _ _).eqTrans
    ((Path.no (Thin.differentUnary (j := 3) (by decide) cell) _ _).eqTrans
    ((Path.no (Thin.miss (j := 2) (by decide) _ _ _ _ cell) _ _).eqTrans
    ((Path.no (Thin.differentUnary (j := 6) (by decide) cell) _ _).eqTrans (Path.yes cell _ _)))))))


open Invoke (instStart restoreMobile)

def inst
    (old : Proof Δ (Replay.active k init (Service.emitAt k (Call.requestAt k other rest))
      (Service.update k (Call.responseAt k alternate fallback)) scanner a i table pc x log labels w shelf ctx xs cs))
    (extra : Proof Δ (Branch.guards k (Left.policyAt k init other rest alternate fallback)
      a i table log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled Inst.rule scanner x ctx)) :
    Proof Δ (Vault.state k init other rest alternate fallback scanner a table
      (instStart i tape pc x log labels w shelf ctx xs cs)) := by
  have both := Replay.recover old
  have pre := Proof.conjLeft both
  have deep := Proof.conjRight both
  have r := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight r))
  have chk := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have diag := MixedDiagonal.reached (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft r)))
  have site := Proof.conjLeft (Proof.conjRight r)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight extra))))))
  have info := instFacts en
  have slots := WidthScan.instanceAtPart (WidthScan.change (Proof.conjLeft info) (.refl _) (Proof.conjLeft (Proof.conjRight data)))
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have prem := Proof.conjRight (Proof.conjRight info)
  have hit := Proof.conjLeft prem
  have eq := Proof.conjRight prem
  have pos := Thin.Instance.pack rows (Proof.conjLeft data) diag inside hit eq
  have ok := Synthesis.atObject (.conjIntro rows (.conjIntro chk (.conjRight deep))) inside hit eq
  refine Invoke.launch old extra (.conjIntro (.conjIntro (Shelf.insert rows pos)
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft chk) (.conjLeft (.conjLeft ok)))
      (TreeCheck.add (.conjRight chk) (.conjRight (.conjLeft ok))))
      (Deep.add (.conjRight deep) (.conjRight ok))))
    (.conjIntro (.conjLeft deep) (.conjIntro (memTail _ (.conjLeft (.conjRight info))) (memHead _ _))))
    ?_ (command pc w xs cs log shelf en)
  have self := Depth.Color.Checked.read diag
    (Prefix.Check.live _ (Env.objectBound (Proof.conjLeft data) (snd (TreeScan.argument x))))
  have guards := Proof.conjRight checked
  refine Vault.includeHead checked (restoreMobile rows (.conjLeft checked) inside hit eq)
    (TagReturn.packObject (k := Left.ReserveCheck.packetGuard) .zero .zero self
      (TagBinding.restoreValid (k := Left.ReserveCheck.packetGuard) inside eq
        (Invoke.align Left.ReserveCheck.packetGuard (.conjLeft guards) hit)))
    (TagReturn.packObject (k := Check.packetGuard k) .zero .zero self
      (TagBinding.restoreValid (k := Check.packetGuard k) inside eq
        (Invoke.align (Check.packetGuard k) (.conjRight guards) hit)))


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
