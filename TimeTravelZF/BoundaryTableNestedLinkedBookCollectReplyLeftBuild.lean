import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftIssue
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

namespace Left
open Support.Check (rep)

namespace ReserveCheck
open ProofTree (inactive rebuild)

def tree (s y f x c : Term n) := Parametric.valid test .zero .zero s .zero y f x c

def positive {j : Nat} (ne : j ≠ 8) : Proof Δ (Inputs.row test d (tagTerm j f) x z) :=
  give _ _ (inactive ne)

def order (s y i j : Term n) :
    let f := joinCode 2 i j
    Proof Δ (tree s y f TriggerDraw.atom (Depth.atom y f TriggerDraw.atom)) :=
  Parametric.make (.conjIntro (positive (by decide))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def combine (z : Term n) (left : Proof Δ (tree s y f x a))
    (right : Proof Δ (tree s y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (tree s y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have L := Parametric.relabel (.refl _) (ProofTree.leftField 9 f g).symmEq (ProofTree.leftField 2 x w).symmEq left
  have R := Parametric.relabel (.refl _) (ProofTree.rightField 9 f g).symmEq (ProofTree.rightField 2 x w).symmEq right
  exact Parametric.make (.conjIntro (positive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 2 x w) (.conjIntro L R))))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def packObject (z b : Term n) (self : Proof Δ (Travel.Agreement.agrees s t t))
    (body : Proof Δ (tree s (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (tree s y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 3 t x).symmEq
  have H := Parametric.relabel (mapTwo (extendFrame false) (.refl y) e) (tailEq (.numeral 10) f).symmEq
    (ProofTree.rightField 3 t x).symmEq body
  exact Parametric.make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 3 t x)
      (.conjIntro (Occurrence.transport e e self) H)))) (inactive (by decide)))))


def wrap (j l : Term n) (self : Proof Δ (Travel.Agreement.agrees s u u))
    (ok : Proof Δ (tree s (Env.extended false w u) (Active.inner c) x z)) :
    Proof Δ (tree s w (.unary TriggerKeys.insertKey (pair j (pair l c)))
      (Edges.proofValue u x) (Edges.proofCode w u j l c x z)) := by
  let env := Env.extended false w u
  have lower := order (Δ := Δ) s env (plus j .one) .zero
  have upper := order (Δ := Δ) s env .zero (plus l .one)
  have both := combine .zero lower (combine .zero upper ok)
  exact Parametric.relabel (.refl _) (Support.Check.Origin.insertKey j l c).symmEq (.refl _)
    (packObject .zero .zero self both)

end ReserveCheck

end Left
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
