import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossVaultPack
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
open Left.Register (papers localData clauses)
open Left
def longer (t x : Term n) : Proof Δ (Internal.lower (size (snoc t x)) (size t)) :=
  replaceBound (Travel.Birth.length _ _).symmEq (.refl _) (withinPrev (withinSelf _))

def twice (t x y : Term n) : Ledger.Extends (rise t) (rise (snoc (snoc t x) y)) :=
  fun h => Ticket.extendOne _ _ (Ticket.extendOne _ _ h)

def saveLeft
    (old : Proof Δ (Left.Dual.valid k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels tape w shelf args vals certs f origin))
    (cells : Proof Δ (current k (Left.policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback)
      a i labels tape log shelf))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))) :
    Proof Δ (savedAt k (Left.policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback) a
      (Left.Register.nextLeft k init other rest alternate fallback a i log labels tape shelf args certs f origin)) := by
  have base := Proof.conjLeft old
  have call := Left.Register.enter base
  have history := Proof.conjLeft (Proof.conjRight (Proof.conjRight base))
  have reserve := Proof.conjRight (Proof.conjRight (Proof.conjRight base))
  have arrival := Left.drive call zero test history (.conjLeft reserve)
  have eqs := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjRight arrival)))
  have pages := Proof.conjLeft eqs
  refine write (.refl _) (onward old cells ?_ (fun h => h) (fun h => h) (withinSelf _))
  intro pol g₀ A d x h
  exact (mapTwo Lists.lookup (PRA.under A pages) (.refl _)).eqTrans h

def saveRight
    (old : Proof Δ (Left.Dual.valid k init (routeAt k other) rest (Queue.route k alternate) fallback scanner
      a i table log labels tape w shelf args vals certs f origin))
    (cells : Proof Δ (current k (Left.policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback)
      a i labels tape log shelf))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 4))) :
    Proof Δ (savedAt k (Left.policyAt k init (routeAt k other) rest (Queue.route k alternate) fallback) a
      (Left.Register.nextRight k init other rest alternate fallback a i log labels tape shelf args certs f origin)) := by
  have base := Proof.conjLeft old
  have call := Left.Register.enter base
  have history := Proof.conjLeft (Proof.conjRight (Proof.conjRight base))
  have book := MobilePair.Bind.weaken (MobilePair.Bind.arrive call zero history)
  have adv := Ticket.send (other := Left.onThree (Left.emitTripAt k) other)
    (alternate := Left.Queue.route k alternate) call zero test book
  have step := Proof.conjLeft (Proof.conjLeft adv)
  refine write (.refl _) (onward old cells ?_ (twice _ _ _) (twice _ _ _)
    (extendBound (longer _ _) (longer _ _)))
  intro pol g₀ A d x h
  exact Book.pairSlot (PRA.under A step) h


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
