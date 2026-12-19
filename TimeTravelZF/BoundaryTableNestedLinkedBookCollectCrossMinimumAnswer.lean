import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMinimumNumbers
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
open Path.Retain
open Source.Quote (form)
open Ledger.Minimum (question goal frame answer argument offerTree)
open Ledger.Minimum.Reply (indexOf)
open Service.Least (alignedTree rebuilt)

def guardAnswer (G : TagReturn.Guard) (A : Aux.F)
    (old : Proof Δ (Check.Cells.tree G s (Ledger.Minimum.frame w j) (Ledger.Minimum.question A) x c)) :
    Proof Δ (Check.Cells.tree G s (Ledger.Minimum.frame w (lhs x)) (val (form A)) (rhs (rhs x)) (Ledger.Minimum.answer A w x c)) := by
  have pair₀ := Proof.conjRight (Parametric.number old)
  have e := NumericLift.pairEq (Δ := Δ) (.lt (.var 0) (.var 1)) (A.substN (Aux.under Aux.nextVar))
  have tree := Parametric.relabel (.refl _) e (.refl _) pair₀
  have kids := Proof.conjRight (Parametric.split tree)
  exact liftGuard G A (Aux.under Aux.nextVar)
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))

def mobileAnswer (A : Aux.F)
    (old : Proof Δ (Parametric.valid ρ N p s log (Ledger.Minimum.frame w j) (Ledger.Minimum.question A) x c))
    (ok : Proof Δ (MobilePair.Tree.ok k labels tape bound s c)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s (Ledger.Minimum.answer A w x c)) := by
  have pair₀ := Proof.conjRight (Parametric.number old)
  have e := NumericLift.pairEq (Δ := Δ) (.lt (.var 0) (.var 1)) (A.substN (Aux.under Aux.nextVar))
  have tree := Parametric.relabel (.refl _) e (.refl _) pair₀
  have kids := Proof.conjRight (Parametric.split tree)
  have body := Proof.impElim (.conjRight (.conjRight (.conjRight (MobilePair.Tree.read old ok)))) (headEq _ _)
  have both := Proof.impElim (.conjLeft (.conjRight (MobilePair.Tree.read tree body))) (headEq _ _)
  exact liftMobile A (Aux.under Aux.nextVar)
    (NumericLift.extendObjects true (lhs x) (.conjLeft (Env.extendEq true w j)))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight both)

def safeTree (k : Nat) (labels tape s w f x c : Term n) :=
  Formula.conj (MobilePair.Tree.ok k labels tape (size tape) s c)
    (.conj (Left.ReserveCheck.tree s w f x c) (Check.tree k s w f x c))

def safeAnswer (A : Aux.F)
    (gate : Proof Δ (Ledger.Minimum.Gate.matchesRow A f (Annotation.frame t) ctx))
    (tree : Proof Δ (archived k N table p b log bound (ProofTree.Context.resume t) f x c))
    (old : Proof Δ (safeTree k labels tape (snapshot k p b) (ProofTree.Context.resume t) f x c)) :
    let w := Ledger.Minimum.Reply.base (Annotation.frame t)
    Proof Δ (safeTree k labels tape (snapshot k p b) (Ledger.Minimum.frame w (lhs x)) (val (form A))
      (rhs (rhs x)) (Ledger.Minimum.answer A w x (alignedTree A t x c))) := by
  let w := Annotation.frame t
  let y := Ledger.Minimum.frame (Ledger.Minimum.Reply.base w) (indexOf w)
  have e := Ledger.Minimum.Reply.owner A gate
  have r := ProofTree.Context.branchEnv (Δ := Δ) (counter t) w
  have eq : Proof Δ (equalEnv y (ProofTree.Context.resume t)) :=
    .conjIntro ((Proof.conjLeft e).eqTrans (Proof.conjLeft r).symmEq)
      ((Proof.conjRight e).eqTrans (Proof.conjRight r).symmEq)
  have source := Parametric.relabel (.refl _) (Proof.conjLeft gate) (.refl _) tree
  have l := Parametric.relabel (.refl _) (Proof.conjLeft gate) (.refl _) (Proof.conjLeft (Proof.conjRight old))
  have r₀ := Parametric.relabel (.refl _) (Proof.conjLeft gate) (.refl _) (Proof.conjRight (Proof.conjRight old))
  exact .conjIntro (mobileAnswer A (PhysicalReturn.reframe eq source) (reframe eq source (.conjLeft old)))
    (.conjIntro (guardAnswer Left.ReserveCheck.packetGuard A (TagReturn.reframe (k := Left.ReserveCheck.packetGuard) eq l))
      (guardAnswer (Check.packetGuard k) A (TagReturn.reframe (k := Check.packetGuard k) eq r₀)))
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
