import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyStay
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

variable {next more : Term n}

def shift (eq : Proof Δ (.eq B b))
    (ok : Proof Δ (.conj (certified k N table p b log labels w f x c)
      (Seal.Tree.ok labels tape bound (snapshot k p b) c))) :
    Proof Δ (.conj (certified k N table p B log labels w f x c)
      (Seal.Tree.ok labels tape bound (snapshot k p B) c)) := by
  have v := Paste.viewEq (Δ := Δ) k (Proof.refl p) eq
  have src := Proof.conjLeft ok
  have chk := Proof.conjRight src
  have hd₀ := Proof.conjLeft chk
  have edge := (mapTwo (paramCourse Ledger.Physical.step) (.refl c) v).eqTrans (Proof.conjLeft hd₀)
  have slot := (mapTwo (paramCourse TreeCheck.step) (.refl c)
    (mapTwo .pairCode (.refl labels) v)).eqTrans (Proof.conjRight hd₀)
  have guard := (mapTwo (paramCourse Seal.Tree.step) (.refl c)
    (mapTwo .pairCode (.refl (pair labels tape)) (mapTwo .pairCode (.refl bound) v))).eqTrans (Proof.conjRight ok)
  exact .conjIntro (.conjIntro (Nested.change (.refl _) eq (.conjLeft src))
    (.conjIntro (.conjIntro edge slot) (.conjRight chk))) guard

def retain (k : Nat) (p P b : Term n) :
    Ledger.PacketPhysicalRows.Raised (snapshot k p b) (snapshot k P b) := by
  unfold Ledger.PacketPhysicalRows.Raised
  rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
  intro Γ w f h
  refine Ledger.Physical.liftEntry (fun hit => (Saved.unchanged _ _ _ _).edge hit) ?_ h
  intro Ξ hit
  have data := unpackEdge hit
  exact projectEdge _ (.conjLeft data) (.conjLeft (.conjRight data)) (.conjRight (.conjRight data))

def prefixDots (k : Nat) (p P b : Term n) :
    Ledger.Stay.Prefix (rise (snapshot k p b)) (rise (snapshot k P b)) := by
  rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
  exact fun h => (mapTwo Lists.lookup (Saved.sameDots _ _ _ _) (.refl _)).eqTrans h

def grow (a : Term n) (E : Ledger.Extends (rise labels) (rise next))
    (T : Ledger.Extends (rise tape) (rise more))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (h : Proof Δ (.conj (certified k N table p b log labels w f x c)
      (Seal.Tree.ok labels tape bound (snapshot k p b) c))) :
    Proof Δ (.conj (certified k N table (savedPage p a) b log next w f x c)
      (Seal.Tree.ok next more bound (snapshot k (savedPage p a) b) c)) := by
  have old := Proof.conjLeft (Proof.conjLeft h)
  have checks := Proof.conjRight (Proof.conjLeft h)
  have head := Proof.conjLeft checks
  refine .conjIntro (.conjIntro (Nested.appendPage a old)
    (.conjIntro (.conjIntro (Ledger.PacketPhysicalRows.preserve (retain _ _ _ _) old (.conjLeft head))
      (Ledger.PacketStay.preserve (prefixDots k p (savedPage p a) b) E old sync (.conjRight head))) (.conjRight checks))) ?_
  refine Seal.ParamKeep.preserve (prefixDots k p (savedPage p a) b) E ?_ T old
    (.conjIntro sync (.conjIntro (withinSelf _) (.conjRight h))) (.conjRight head)
  rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
  exact Saved.unchanged _ _ _ _

def growTick (a : Term n) (E : Ledger.Extends (rise labels) (rise next))
    (T : Ledger.Extends (rise tape) (rise more))
    (len : Proof Δ (.eq (size labels) (size p))) (pos : Proof Δ (Inputs.inRange p .zero))
    (pages : Proof Δ (Identity.archive k p))
    (h : Proof Δ (atTick k labels tape N p table log j u w f x c)) :
    Proof Δ (atTick k next more N (savedPage p a) table log j u w f x c) := by
  have src := Proof.conjLeft h
  have lt := replaceBound (View.mappedSize _ _ _) (.refl _) (Grid.inside src)
  have hit := Inputs.available (g := p) (i := j) lt
  have sync := syncSaved len pos (Identity.page pages hit)
  have eq := Inputs.value (Travel.Birth.old (cell a .zero) hit)
  have projected : Proof Δ (Travel.slot (fst (snapshot k p a)) j u) :=
    (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans src
  exact .conjIntro ((mapTwo Lists.lookup (pairFields.left _ _).symmEq (.refl _)).eqTrans
    (Preserve.oldPage a projected)) (shift eq (grow a E T sync (.conjRight h)))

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
