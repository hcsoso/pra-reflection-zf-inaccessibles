import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftPivot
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

def markedAt (b x : Term n) := mem (companions b) (pair x (.unary .succ x))

def marksEq (eq : Proof Δ (.eq b u)) :
    Proof Δ (.eq (companions b) (companions u)) :=
  mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))

def inSeries (k : Nat) (N p : Term n) (len : Nat) (hit : Proof Δ (markedAt b x)) :
    Proof Δ (markedAt (Series.body k N p (debit b) .zero len) x) := by
  induction len with
  | zero =>
    have read : Proof Δ (.eq (companions (debit b)) (companions b)) :=
      (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
        (pairFields.right _ _))).eqTrans (pairFields.left _ _)
    exact changeMem read hit
  | succ j ih =>
    exact changeMem (marksAfter k N (Series.logAt k N p (debit b) .zero j)
      (Series.body k N p (debit b) .zero j) (Series.flag j) .zero .one _) (catLeft _ ih)

def atBirth (k : Nat) (N p b x q : Term n) (len : Nat) :
    let u := Insertion.board k N p b x (Permanent.level k b x)
    Proof Δ (markedAt (Series.body k N q (debit u) .zero len) (Permanent.width k b)) := by
  have ab := Proof.conjLeft (Insertion.both (Δ := Δ) (k := k) (b := b) (x := x) N p (.refl _))
  exact inSeries _ _ _ _ ((mapTwo Lists.member (.refl _)
    (mapTwo .pairCode (.refl _) (Insertion.middleEq k N p b x).symmEq)).eqTrans ab)

def birthMarkLaw (k len : Nat) (N p b x q : Term n) :=
  let u := Insertion.board k N p b x (Permanent.level k b x)
  markedAt (Series.body k N q (debit u) .zero len) (Permanent.width k b)

def atBirthInPRA (k len : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (birthMarkLaw k len (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  exact atBirth _ _ _ _ _ _ _

def returnedMark (eq : Proof Δ (.eq B (Merge.output k u b q)))
    (old : Proof Δ (markedAt u x)) : Proof Δ (markedAt B x) := by
  have page := eq.eqTrans (Merge.restoreEq k b q (PairRange.allPairs (controls u)).symmEq)
  exact changeMem (marksEq page) (Merge.keepMark _ _ _ _ _ old)

def reserved (z : Term n) := markedAt (Shelf.saved z) (rep (Annotation.frame (note z)))

def restoreMark (link : Proof Δ (Selected.linked k policy g i z))
    (old : Proof Δ (reserved z)) :
    Proof Δ (markedAt (Batch.Mixed.now k policy g (.unary .succ i)).board
      (rep (Annotation.frame (note z)))) := by
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight link)))
  exact returnedMark eq old

def restoreLaw (k : Nat) (policy : Program 3) (g i z : Term n) :=
  Formula.imp (Selected.linked k policy g i z) (.imp (reserved z)
    (markedAt (Batch.Mixed.now k policy g (.unary .succ i)).board (rep (Annotation.frame (note z)))))

def restoreInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (restoreLaw k policy (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact restoreMark (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
