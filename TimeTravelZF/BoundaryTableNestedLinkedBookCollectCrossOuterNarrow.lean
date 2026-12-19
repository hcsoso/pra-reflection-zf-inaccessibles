import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterCarry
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
def restriction (scanner : Program 3) (x ctx : Term n) :=
  let h := TreeScan.argument x
  Formula.conj (.eq x (unaryCell 1 h ctx (lhs x)))
    (.conj (Travel.sub h ctx) (TreeScan.provesAt scanner (lhs x) h))

def keep (d : Nat)
    (enabled : Proof Δ (TreeScan.enabled (Keep.rule d) scanner x ctx)) :
    Proof Δ (restriction scanner x ctx) := by
  have parts := Keep.elim enabled
  exact .conjIntro (.conjLeft parts) (.conjIntro (Links.subsetBridge d (.conjLeft (.conjRight parts)))
    (.conjRight (.conjRight parts)))

def single
    (enabled : Proof Δ (TreeScan.enabled Single.rule scanner x ctx)) :
    Proof Δ (restriction scanner x ctx) := by
  let h := Single.one (Single.item x)
  have details := Single.elim enabled
  have cell := Proof.conjLeft details
  have eq : Proof Δ (.eq (TreeScan.argument x) h) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  have sub := subCons (Links.memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact .conjIntro (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (.refl _))) (.conjIntro ((mapTwo Lists.included eq (.refl _)).eqTrans sub)
    ((mapTwo (TreeScan.checkAt scanner) (.refl _) eq).eqTrans (.conjRight (.conjRight details))))

def fresh
    (enabled : Proof Δ (TreeScan.enabled TreeScan.Fresh.keepRule scanner x ctx)) :
    Proof Δ (restriction scanner x ctx) := by
  let h := TreeScan.argument x
  have details := TreeScan.Fresh.keepElim enabled
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof Δ (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof Δ (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken TreeScan.Fresh.bank (Travel.weaken TreeScan.Fresh.banks diag))
  exact .conjIntro cellEq (.conjIntro inclusion (.conjRight (.conjRight details)))


def narrowed (i tape pc x log labels w shelf ctx xs cs : Term n) :=
  let h := TreeScan.argument x
  Branch.pack (.unary .succ i) (padLabels tape 2)
    (Replay.pack pc (lhs x) log (padLabels labels 2) w shelf h
      (Reindex.subset ctx h xs) (Reindex.subset ctx h cs))

def narrow
    (old : Proof Δ (Replay.active k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt fallback))
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (Unary.emitAt rest)
      (Shared.update k (Unary.decideAt fallback))) a i table log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (restriction scanner x ctx)) :
    let t := narrowed i tape pc x log labels w shelf ctx xs cs
    Proof Δ (Branch.state k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt fallback))
      scanner a (fst t) table (fst (snd t)) (snd (snd t))) := by
  have ready := Replay.recover old
  have shape := Proof.conjLeft ok
  have sub := Proof.conjLeft (Proof.conjRight ok)
  have child := Unary.step (.conjLeft ready) shape sub (.conjRight (.conjRight ok))
  have pulse := Unary.play (Proof.conjLeft ready) (Thin.select _ _ _ _ _ _ shape)
  have guard := restrict (carry old (.conjLeft pulse) safe) sub
  have out := Replay.enter child (Deep.restrict (.conjRight ready) sub)
  have top := Proof.refl (Δ := Δ) (narrowed i tape pc x log labels w shelf ctx xs cs)
  exact Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write (rightField (rightField top)) out guard)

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
