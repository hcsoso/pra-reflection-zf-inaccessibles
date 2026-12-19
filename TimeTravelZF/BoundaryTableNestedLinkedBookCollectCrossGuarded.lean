import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossBranches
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
namespace Answer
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
open Path.Retain
namespace PreserveRows
variable {G : TagReturn.Guard}


def denialAtAny (t : Term n) (old : Proof Δ (Check.Cells.tree G s y (Exit.neg f) x c)) :
    Proof Δ (Check.Cells.tree G t y (Exit.neg f) x c) := by
  have row := Parametric.active old
  have tag := headEq (Δ := Δ) (.numeral 8) f
  refine Parametric.changeCert (Proof.conjLeft old) (Parametric.make (.conjIntro (G.change (.refl _) row)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · exact .absurd (.impElim (Anchor.distinct 8 9 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 10 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 11 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))


def Copies (k : Nat) (G : TagReturn.Guard) (Δ : List (Formula n)) :=
  ∀ {N p b w v f x c : Term n},
    Proof Δ (Check.Cells.tree G (snapshot k (savedPage p (debit b)) (Return.now k N p (debit b))) v f x c) →
    Proof Δ (Check.Cells.tree G (finalState k N p b w) (Nested.Right.moved k (debit b) v) f
      (ProofTree.Move.proofAt (copyAt k N p b w c)) (copyAt k N p b w c))

def reserveCopies : Copies k Left.ReserveCheck.packetGuard Δ := by
  intro N p b w v f x c old
  exact Left.ReserveCheck.Transport.copyTree (debit b) (keyRecord k N w) (Return.marker k N p (debit b))
    (keyRecord k N w) (prior w) (rep w) old

def crossCopies : Copies k (Check.packetGuard k) Δ := by
  intro N p b w v f x c old
  exact Check.Transport.copyTree (debit b) (keyRecord k N w) (Return.marker k N p (debit b))
    (keyRecord k N w) (prior w) (rep w) old

def rows (G : TagReturn.Guard) (s w ctx xs cs : Term n) :=
  Parametric.Checked.checks G.op .zero .zero s .zero w ctx xs cs

def insert (old : Proof Δ (rows G s w args vals certs))
    (new : Proof Δ (Check.Cells.tree G s w f x c)) :
    Proof Δ (rows G s w (TreeScan.push f args) (TreeScan.push x vals) (TreeScan.push c certs)) := by
  have e := (Parametric.ownerEq new).symmEq
  have h := mapOne bindings e
  exact Inputs.extend old (Parametric.Checked.give
    (.conjIntro (Parametric.relabel e (.refl _) (.refl _) new)
      (.conjIntro (mapOne .leftCode h) (mapOne .rightCode h))))

def checked (G : TagReturn.Guard) (k : Nat) (N p b t x c P B : Term n) :=
  rows G (snapshot k P B) (recipient k b (Annotation.frame t) (lhs x))
    (formulas t) (arguments k N p b t x c) (proofs k N p b t x c)

def rebuild (copy : Copies k G Δ)
    (pages : Proof Δ (.eq P (savedPage p (debit b))))
    (boardEq : Proof Δ (.eq B (joined k N p b (Annotation.frame t))))
    (self : Proof Δ (Travel.Agreement.agrees (snapshot k P B) (witnessAt x) (witnessAt x)))
    (cmp : Proof Δ (relationAt k N p b t (lhs x) (witnessAt x)))
    (rel : Proof Δ (denialMatch k N p b t (lhs x)))
    (old : Proof Δ (PreserveRows.parts G (snapshot k p b) t x c)) :
    Proof Δ (checked G k N p b t x c P B) := by
  let w := Annotation.frame t
  let a := keyRecord k N w
  let m := Return.marker k N p (debit b)
  let U := Return.now k N p (debit b)
  have eq := Paste.viewEq k pages boardEq
  have held := shift U a m a (prior w) (rep w) (Proof.conjLeft old)
  have body := TagReturn.rebuildValid (k := G) (t := .zero) (h := .zero) cmp held
  have yes := build (roofImage k b w) self (place (G := G) eq body)
  have moved := copy (w := w) (N := N) (p := p) (b := b)
    (denialAtAny _ (Proof.conjRight old))
  have no := TagReturn.rebuildValid (k := G) (t := .zero) (h := .zero) rel moved
  exact insert (insert (Inputs.initial _ _) (place (G := G) eq no)) yes

end PreserveRows
end Answer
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
