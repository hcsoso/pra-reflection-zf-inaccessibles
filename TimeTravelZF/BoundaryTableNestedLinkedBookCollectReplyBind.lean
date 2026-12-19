import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyMobileRecover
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
open Path.Retain

def sealEntry (dir : Proof Δ (ReturnChecks.aligned s y v g f))
    (old : Proof Δ (MobilePair.entry k labels tape bound s y g x)) :
    Proof Δ (MobilePair.entry k labels tape bound s v f x) := by
  have board := Proof.conjRight (Proof.conjLeft dir)
  have phys := Proof.conjLeft (Proof.conjLeft dir)
  have cmp := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight dir)))
  let P := Formula.eq (hd f) .one
  have tag := (PRA.under P (Proof.conjLeft (ObjectWalk.expose cmp))).eqTrans assumeEq
  have pts := Facts.pairPoints (idx := 1) (by decide) (PRA.under P cmp) tag
  have rel := Color.agree (PRA.under P board) (Proof.conjRight pts)
  refine .impIntro (Seal.mapAt (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel))
    (.impElim (PRA.under P old) tag) ?_)
  intro A B data
  exact .conjIntro (Seal.rebind (PRA.under A (PRA.under B (PRA.under P phys)))
    (Ledger.Physical.forward (PRA.under A (PRA.under B (.conjLeft pts))))
    (Ledger.Physical.forward (PRA.under A (PRA.under B (.conjRight pts))))
    (.refl _) (.conjLeft data)) (.conjRight data)

def sealCheck (k : Nat) : Path.Retain.Check := ⟨MobilePair.Tree.step k,.seal⟩

def regroup (k : Nat) (key s c : Term n) :
    Proof Δ (.eq (MobilePair.Tree.value k (fst (fst key)) (snd (fst key)) (snd key) s c)
      (.binary (paramCourse (sealCheck k).step) c ((sealCheck k).params key s))) :=
  mapTwo (paramCourse (MobilePair.Tree.step k)) (.refl _) (mapTwo .pairCode (PairRange.allPairs (fst key)) (.refl _))

def sealProof (k : Nat) (ρ : Program 2) : ReturnChecks.Preserved ρ (sealCheck k) where
  read := by
    intro n Γ N p s log y g x c key tree chk
    have raw := Proof.conjRight (MobilePair.Tree.read tree ((regroup k key s c).eqTrans chk))
    have l := (regroup k (Δ := Γ) key s (lhs c)).symmEq
    have r := (regroup k (Δ := Γ) key s (rhs c)).symmEq
    refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · have h := Proof.impElim (PRA.under (.eq (hd g) (.numeral 9)) (.conjLeft raw)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft h)) ((PRA.under _ r).eqTrans (.conjRight h))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight raw))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight raw))) assumeEq)
  make := by
    intro n Γ N p s log y g x c key v f a b dir tree chk kids
    have h := Proof.conjLeft (MobilePair.Tree.read tree ((regroup k key s c).eqTrans chk))
    have l  := regroup k (Δ := Γ) key s a
    have r  := regroup k (Δ := Γ) key s b
    refine (regroup k _ _ _).symmEq.eqTrans (MobilePair.Tree.make _ _ (.conjIntro (sealEntry dir h)
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
    · have both := Proof.impElim (PRA.under (.eq (hd f) (.numeral 9)) (.conjLeft kids)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft both)) ((PRA.under _ r).eqTrans (.conjRight both))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight kids))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight kids))) assumeEq)

def sealAt (k : Nat) (labels tape bound s c : Term n) :
    Proof Δ (.eq (.binary (paramCourse (sealCheck k).step) c ((sealCheck k).params (pair (pair labels tape) bound) s))
      (MobilePair.Tree.value k labels tape bound s c)) :=
  mapTwo (paramCourse (MobilePair.Tree.step k)) (.refl _) (mapTwo .pairCode (pairFields.left _ _)
    (mapTwo .pairCode (pairFields.right _ _) (.refl _)))

def transfer (phys : Proof Δ (Ledger.Floyd.physical s)) (color : Proof Δ (Color.coherent s))
    (matched : Proof Δ (PhysicalReturn.matchAt s y v g f))
    (old : Proof Δ (Parametric.valid ρ N p s log y g x c))
    (chk : Proof Δ (MobilePair.Tree.ok k labels tape bound s c)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s (Path.Retain.rebuild .zero v f x c .zero y g)) := by
  have dir : Proof Δ (ReturnChecks.aligned s y v g f) := .conjIntro (.conjIntro phys color) (.conjRight matched)
  exact (sealAt k labels tape bound s _).symmEq.eqTrans
    (ReturnChecks.preserve (key := pair (pair labels tape) bound) (sealProof k ρ) dir old
      ((sealAt k labels tape bound s c).eqTrans chk))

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
