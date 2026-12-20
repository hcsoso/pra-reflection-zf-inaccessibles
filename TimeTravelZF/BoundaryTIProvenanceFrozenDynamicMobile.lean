import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicGuard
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
namespace Lower
open Left.Register (clock papers localData clauses)
open Service.Least (two formulas replies certificates)
open Ledger.Minimum.Gate (catalog)
open Source.Quote (form)
open TreeScan.Library.Encode (ident)

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize renaming formula → dynCode, shape → dynShape
def dynamicAtomic (j : Nat) (one : j ≠ 1) (lo : j < 9) (P : Term n) (c : Term n) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s
      (TreeScan.node (Cert.header (tagTerm j P) x y c) .zero .zero)) :=
  idle c (.refl _) one (DynamicLift.terminal j lo P)

def dynamicMobile {y v x c : Term n} (params args₀ : List (Term n)) (d₁ d₂ : Nat) (A : Aux.F)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (old : Proof Δ (Parametric.valid ρ N p s log y (dynCode params d₁ A) x c))
    (ok : Proof Δ (MobilePair.Tree.ok k labels tape bound s c)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s (DynamicLift.rebuild args₀ d₂ A v x c)) := by
  cases A
  case eq => exact dynamicAtomic 0 (by decide) (by decide) _ _
  case mem i j =>
    have dst := Proof.refl (Δ := Δ) (joinCode 1 (.numeral i) (.numeral j))
    have entry := sameEntry e (Proof.conjLeft (MobilePair.Tree.read old ok))
    exact MobilePair.Tree.make _ _ (.conjIntro entry (.conjIntro (inactiveAt dst (by decide))
      (.conjIntro (inactiveAt dst (by decide)) (inactiveAt dst (by decide)))))
  case prec => exact dynamicAtomic 2 (by decide) (by decide) _ _
  case roof => exact dynamicAtomic 3 (by decide) (by decide) _ _
  case bank => exact dynamicAtomic 4 (by decide) (by decide) _ _
  case row => exact dynamicAtomic 5 (by decide) (by decide) _ _
  case numEq => exact dynamicAtomic 6 (by decide) (by decide) _ _
  case lt => exact dynamicAtomic 7 (by decide) (by decide) _ _
  case neg => exact dynamicAtomic 8 (by decide) (by decide) _ _
  case conj A B =>
    have dst := Proof.refl (Δ := Δ) (joinCode 9 (dynCode args₀ d₂ A) (dynCode args₀ d₂ B))
    have tree := old
    have kids := Proof.conjRight (Parametric.split tree)
    have both := Proof.impElim (.conjLeft (.conjRight (MobilePair.Tree.read tree ok))) (headEq _ _)
    have l := dynamicMobile params args₀ d₁ d₂ A e (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft both)
    have r := dynamicMobile params args₀ d₁ d₂ B e (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight both)
    exact MobilePair.Tree.make _ _ (.conjIntro (inactiveAt (j := 1) dst (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
        (.conjIntro (inactiveAt dst (by decide)) (inactiveAt dst (by decide)))))
  case ex A =>
    have dst := Proof.refl (Δ := Δ) (tagTerm 10 (dynCode args₀ d₂ A))
    have tree := old
    have child := Proof.impElim (.conjLeft (.conjRight (.conjRight (MobilePair.Tree.read tree ok)))) (headEq _ _)
    have body := dynamicMobile params args₀ d₁ d₂ A (NumericLift.extendObjects false _ e)
      (.conjRight (.conjRight (Parametric.object tree))) child
    exact MobilePair.Tree.make _ _ (.conjIntro (inactiveAt (j := 1) dst (by decide))
      (.conjIntro (inactiveAt dst (by decide))
        (.conjIntro (.impIntro (PRA.under _ body)) (inactiveAt dst (by decide)))))
  case exN A =>
    have dst := Proof.refl (Δ := Δ) (tagTerm 11 (dynCode args₀ (d₂+1) A))
    have tree := old
    have child := Proof.impElim (.conjRight (.conjRight (.conjRight (MobilePair.Tree.read tree ok)))) (headEq _ _)
    have body := dynamicMobile params args₀ (d₁+1) (d₂+1) A (NumericLift.extendObjects true _ e)
      (.conjRight (Parametric.number tree)) child
    exact MobilePair.Tree.make _ _ (.conjIntro (inactiveAt (j := 1) dst (by decide))
      (.conjIntro (inactiveAt dst (by decide))
        (.conjIntro (inactiveAt dst (by decide)) (.impIntro (PRA.under _ body)))))
termination_by structural A
end Lower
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
