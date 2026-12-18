import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeaf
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

def pay (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (rightData k labels tape N p (debit b) table log key F xs w x c) := by
  have pos := Proof.conjRight (Proof.conjRight h)
  have board := Proof.conjLeft (Proof.conjRight pos)
  have old := Proof.conjRight (Proof.conjRight pos)
  have atKey := Proof.conjRight (Proof.conjRight old)
  have env := Proof.conjRight (Proof.conjRight atKey)
  have nums := Proof.conjRight (Proof.conjRight env)
  have checks := Proof.conjRight nums
  have sync := syncSaved (Proof.conjLeft h) (Proof.conjLeft pos) (Proof.conjLeft board)
  refine .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft pos) (.conjIntro (Prefix.Check.debitState board)
      (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old)) ?_)))))
  refine .conjIntro (Preserve.debitDot (.conjLeft atKey))
    (.conjIntro (.conjLeft (.conjRight atKey)) (.conjIntro (.conjLeft env)
      (.conjIntro (.conjLeft (.conjRight env)) (.conjIntro (.conjLeft nums) ?_))))
  refine transport ?_ ?_ (fun hit => hit) (fun hit => hit) (withinSelf _) sync checks
    (Nested.pay (.conjLeft (.conjLeft checks)))
  · change Ledger.Stay.Prefix _ (rise (Preserve.paid k p b))
    rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact fun hit => Preserve.debitDot hit
  · change Ledger.Seal.Geometry.Moves _ (rise (Preserve.paid k p b))
    rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact ⟨fun hit => (Preserve.debitDirected _ _ _).edge hit,fun hit => chargeEdge hit⟩

def rebase (eq : Proof Δ (.eq P p)) (h : Proof Δ (valid k labels tape N p table log)) :
    Proof Δ (valid k labels tape N P table log) := by
  have cfg := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode eq (Proof.refl (pair table log)))
  have args := mapTwo .pairCode (Proof.refl (pair labels tape)) cfg
  exact (mapTwo (Inputs.check (Entries.step (inspect k))) (.refl (size tape))
    (mapTwo .pairCode (.refl tape) args)).eqTrans h



def relocate (pages : Proof Δ (.eq P p)) (eq : Proof Δ (.eq B b))
    (ok : Proof Δ (.conj (certified k N table p b log labels w f x c)
      (Seal.Tree.ok labels tape bound (snapshot k p b) c))) :
    Proof Δ (.conj (certified k N table P B log labels w f x c)
      (Seal.Tree.ok labels tape bound (snapshot k P B) c)) := by
  have v := Paste.viewEq (Δ := Δ) k pages eq
  have src := Proof.conjLeft ok
  have chk := Proof.conjRight src
  have hd₀ := Proof.conjLeft chk
  have edge := (mapTwo (paramCourse Ledger.Physical.step) (.refl c) v).eqTrans (Proof.conjLeft hd₀)
  have slot := (mapTwo (paramCourse TreeCheck.step) (.refl c)
    (mapTwo .pairCode (.refl labels) v)).eqTrans (Proof.conjRight hd₀)
  have guard := (mapTwo (paramCourse Seal.Tree.step) (.refl c)
    (mapTwo .pairCode (.refl (pair labels tape)) (mapTwo .pairCode (.refl bound) v))).eqTrans (Proof.conjRight ok)
  exact .conjIntro (.conjIntro (Nested.change pages eq (.conjLeft src))
    (.conjIntro (.conjIntro edge slot) (.conjRight chk))) guard

def negative (tree : Proof Δ (Parametric.valid ρ N p s log w (rightHole F) x c))
    (guard : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (rhs (rhs (lhs c)))) := by
  have obj := Proof.conjRight (Proof.conjRight (Parametric.object tree))
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (read tree guard)))) (headEq _ _)
  have kids := Proof.impElim (Proof.conjLeft (Proof.conjRight (read obj h))) (headEq _ _)
  have rest := Proof.conjRight (Proof.conjRight (Parametric.split obj))
  have branch := Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) rest
  exact .conjRight (.impElim (.conjLeft (.conjRight (read branch (.conjRight kids)))) (headEq _ _))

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
