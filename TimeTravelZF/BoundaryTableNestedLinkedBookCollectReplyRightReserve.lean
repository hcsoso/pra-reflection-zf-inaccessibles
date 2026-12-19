import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftContinue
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
namespace Issue

def pay (ok : Proof Δ (tree (snapshot k p b) y f x c)) :
    Proof Δ (tree (Preserve.paid k p b) y f x c) := by
  refine Tape.carry ?_ ok
  rw [Preserve.riseSnapshot,Preserve.risePaid]
  exact Preserve.debitDirected _ _ _

def draw (N d a flag e : Term n) (ok : Proof Δ (tree (snapshot k p b) y f x c)) :
    Proof Δ (tree (Preserve.current k N p b d a flag e) y f x c) := by
  refine Tape.carry ?_ ok
  rw [Preserve.riseSnapshot,Preserve.riseCurrent]
  exact Preserve.directed _ _ _ _ _ _ _ _

def save (N : Term n) (old : Proof Δ (Tape.valid tape))
    (yes : Proof Δ (tree (snapshot k p b) (Env.extended false w (lhs x))
      (insMatrix F) (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))) :
    Proof Δ (Tape.valid (pairTape k N p (debit b) tape w x c F)) := by
  have first := draw N .zero .zero .one (.binary (Machine.upperEdges k) (debit b) .zero) (pay yes)
  exact Tape.store (lhs x) (Facts.pt w .zero) _ (Tape.blank old) first

def denialAtAny (t : Term n) (old : Proof Δ (tree s y (Exit.neg f) x c)) :
    Proof Δ (tree t y (Exit.neg f) x c) := by
  have row := take (Parametric.active old)
  have tag := headEq (Δ := Δ) (.numeral 8) f
  refine Parametric.changeCert (Proof.conjLeft old) (Parametric.make (.conjIntro (give _ _ row)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · exact .absurd (.impElim (Anchor.distinct 8 9 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 10 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 11 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))

def literal (s y m : Term n) :
    Proof Δ (tree s y literalCode m (Depth.atom y literalCode m)) :=
  Parametric.make (.conjIntro (positive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (ProofTree.inactive (by decide)))))

def split (old : Proof Δ (tree s w (joinCode 9 f g) x c)) :
    Proof Δ (.conj (tree s w f (lhs x) (lhs c)) (tree s w g (rhs x) (rhs c))) := by
  have kids := Proof.conjRight (Parametric.split old)
  exact .conjIntro (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))

def publish (t : Term n)
    (safe : Proof Δ (Safe.insertion true N (snapshot k p b) labels (note z) (refAt (fst z))))
    (old : Proof Δ (tree (snapshot k p b) (ProofTree.Context.resume (note z)) (source z) x c))
    (cells : Proof Δ (Tape.valid tape)) :
    let w := ProofTree.Context.resume (note z)
    let v := Env.extended false w (lhs x)
    let F := bodyOf (Annotation.frame (note z))
    let m := pairProof k N p (debit b) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
    Proof Δ (.conj (rows t v (Service.Least.two literalCode (Exit.neg literalCode))
      (Service.Least.two m (rhs (rhs (rhs x))))
      (Service.Least.two (Depth.atom v literalCode m) (rhs (rhs (lhs c)))))
      (Tape.valid (pairTape k N p (debit b) tape w x c F))) := by
  have data := Proof.conjRight (Proof.conjRight safe)
  have same := Proof.conjLeft (Proof.conjLeft (Proof.conjRight data))
  have obj := Parametric.object (Parametric.relabel (.refl _) same (.refl _) old)
  have rest := Proof.conjRight (split (Proof.conjRight (Proof.conjRight obj)))
  have kids := split rest
  exact .conjIntro (insert (insert (empty _ _) (denialAtAny t (.conjRight kids))) (literal _ _ _))
    (save N cells (.conjLeft kids))

end Issue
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
