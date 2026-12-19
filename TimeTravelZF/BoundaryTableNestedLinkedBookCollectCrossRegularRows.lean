import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularLiteral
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain

def positiveAtom (G : TagReturn.Guard) (s w i j m : Term n) :
    Proof Δ (Check.Cells.tree G s w (joinCode 1 i j) m (Depth.atom w (joinCode 1 i j) m)) :=
  Parametric.make (.conjIntro (G.positive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (ProofTree.inactive (by decide)))))

def memberAt (G : TagReturn.Guard) (s a y m : Term n) :
    Proof Δ (Check.Cells.tree G s (Seal.Regular.frame a y) memberFormula m (memberTree a y m)) :=
  Parametric.relabel (.refl _) Seal.Regular.memberCode.symmEq (.refl _) (positiveAtom G s _ .one .zero m)

def prepareRows (d : Term n)
    (old : Proof Δ (allowed k (repack (Cert.pointer c))))
    (fresh : Proof Δ (condition k labels tape s y a m)) :
    Proof Δ (Vault.checked k labels tape s (Seal.Regular.frame a y) depsCtx
      (stash d m) (pairTrees a y d c m)) := by
  let V := Seal.Regular.frame a y
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) V))
  have left := (Env.readMap reps .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have right := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  have lit := atom (w := V) (i := .one) (j := .zero) left right fresh
  have empty : Proof Δ (Vault.checked k labels tape s V .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _) (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  have row := Vault.includeHead empty lit (memberAt Left.ReserveCheck.packetGuard _ _ _ _)
    (memberAt (Check.packetGuard k) _ _ _ _)
  have deny := negativeAt s V goal d old
  exact Vault.includeHead row (inert _ _ _ _ _ _ _ _) (.conjLeft deny) (.conjRight deny)

def freshPointer (k : Nat) (u : Term n)
    (reg : Proof Δ (Transfer.Dest.regular t r)) :
    Proof Δ (.conj (Left.ReserveCheck.atRecord t u) (Check.atRecord k t u)) := by
  have mode := Service.regularMode reg
  exact .conjIntro
    (.impIntro (.impIntro (.absurd (.impElim (Anchor.distinct 1 3 (by decide))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))
    (.impIntro (.impIntro (.absurd (.impElim (Anchor.distinct 1 5 (by decide))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))

def ticket (ok : Proof Δ (Service.Regular.Refill.admitted k N log a y d m src)) :
    let w := Seal.Regular.frame a y
    let c := Cutting.cert k N .zero question .zero log w (stash d m) depsCtx src
    Proof Δ (allowed k (repack (Cert.pointer c))) := by
  let w := Seal.Regular.frame a y
  let z := Cutting.ptr k N .zero question .zero log w (stash d m) depsCtx src
  let x := Cutting.value k N .zero .zero w (stash d m) src
  have raw := freshPointer k (Series.body k N src.log (debit src.board) .zero 1) (Proof.conjRight (Proof.conjRight ok))
  have h : Proof Δ (allowed k z) := .conjIntro (Left.ReserveCheck.pack _ _ _ _ _ _ _ (.conjLeft raw))
    (Check.pack _ _ _ _ _ _ _ (.conjRight raw))
  have trees := negativeAt .zero w question x h
  exact repacked (.conjIntro
    (.impElim (Left.ReserveCheck.take (Parametric.active (.conjLeft trees))) (headEq _ _))
    (.impElim (Check.take (Parametric.active (.conjRight trees))) (headEq _ _)))

end Refill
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
