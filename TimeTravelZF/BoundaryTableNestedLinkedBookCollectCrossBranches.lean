import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossDual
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


def parts (G : TagReturn.Guard) (s t x c : Term n) :=
  let w := Annotation.frame t
  Formula.conj (Check.Cells.tree G s (oldEnv t (lhs x) (witnessAt x)) (matrix w) (matrixValue x) (matrixCert c))
    (Check.Cells.tree G s (Env.extended false (ProofTree.Context.resume t) (lhs x))
      (negative w) (rhs (rhs (rhs x))) (denialCert c))

def split (old : Proof Δ (Check.Cells.tree G s w (joinCode 9 f g) x c)) :
    Proof Δ (.conj (Check.Cells.tree G s w f (lhs x) (lhs c)) (Check.Cells.tree G s w g (rhs x) (rhs c))) := by
  have kids := Proof.conjRight (Parametric.split old)
  exact .conjIntro (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))

def branches (safe : Proof Δ (Safe.collection N s t r))
    (old : Proof Δ (Check.Cells.tree G s (ProofTree.Context.resume t) (sourceF r) x c)) :
    Proof Δ (PreserveRows.parts G s t x c) := by
  have fact := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight safe)))
  have obj := Parametric.object (Parametric.relabel (.refl _) fact (.refl _) old)
  have pair := split (G := G) (.conjRight (.conjRight obj))
  have kids := split (Proof.conjRight pair)
  have arg := Parametric.object (Proof.conjLeft kids)
  exact .conjIntro (.conjRight (.conjRight arg)) (.conjRight kids)

def build (j : Term n)
    (self : Proof Δ (Travel.Agreement.agrees s y y))
    (old : Proof Δ (Check.Cells.tree G s (Env.extended false w y) f x c)) :
    Proof Δ (Check.Cells.tree G s w (target f) (positiveValue y j x)
      (Seal.Back.combinedTree w y f (member j) x c)) := by
  have leaf : Proof Δ (Check.Cells.tree G s (Env.extended false w y) Seal.Back.roofFormula (member j)
      (Depth.atom (Env.extended false w y) Seal.Back.roofFormula (member j))) :=
    Parametric.make (.conjIntro (G.positive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))
  exact TagReturn.packObject (k := G) (y := w) (f := targetJoin Seal.Back.roofFormula f)
    (x := evidencePair (member j) x) .zero .zero self (TagReturn.combine (k := G) .zero leaf old)

def shift (B a d pivot j z : Term n)
    (old : Proof Δ (Check.Cells.tree G (snapshot k p b) y f x c)) :
    Proof Δ (Check.Cells.tree G (snapshot k (savedPage p (debit b))
      (Merge.output k (debit b) B (Travel.fields a d pivot j z))) y f x c) := by
  have paid : Proof Δ (Check.Cells.tree G (Preserve.paid k p b) y f x c) := by
    refine Check.Cells.carry ?_ old
    rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact Preserve.debitDirected _ _ _
  exact Check.Cells.restore _ _ _ _ _ _
    (Check.Cells.replaceArchive (archive k (savedPage p (debit b))) paid)

def place (eq : Proof Δ (.eq t s)) (ok : Proof Δ (Check.Cells.tree G s y f x c)) :
    Proof Δ (Check.Cells.tree G t y f x c) := by
  have arg := mapTwo .pairCode (Proof.refl .zero) (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode eq (.refl .zero)))
  exact .conjIntro (.conjLeft ok)
    ((mapTwo (paramCourse (Parametric.step G.op)) (.refl c) arg).eqTrans (.conjRight ok))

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
