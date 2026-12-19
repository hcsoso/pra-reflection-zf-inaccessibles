import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyCredit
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

namespace Credit

def register (k : Nat) (N pc f : Term n) (src : Row n)
    (old : Proof Δ (funded log)) (ok : Proof Δ (condition (Pages.page k N src) .zero w)) :
    Proof Δ (funded (nextLog k N log f src.log (debit src.board) pc w)) := by
  let p := src.log
  let b := debit src.board
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := Opening.Birth.roof (Reserve.time k N p b .zero 0) N (Grid.indices x)
  let d := Opening.Birth.roof (Reserve.time k N p b .zero 1) N (Grid.indices z)
  let u := Pages.page k N src
  have e := Mixed.freshTarget (Δ := Δ) log f x z x a d u a pc w
  exact Entries.append old ((mapTwo inspect e (.refl _)).eqTrans (encode _ _ _ _ _ _ _ _ _ ok))

def ordinary (old : Proof Δ (funded log)) (nz : Proof Δ (nonzeroTerm (Annotation.left t))) (r : Term n) :
    Proof Δ (funded (snoc log (Links.target t r))) :=
  add old (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq))) r

def otherMode {j : Nat} (ne : j ≠ 4)
    (eq : Proof Δ (.eq (Support.Check.which w) (.numeral j))) (u l : Term n) :
    Proof Δ (condition u l w) :=
  .impIntro (PRA.under _ (.impIntro (.absurd (.impElim (Anchor.distinct _ _ ne)
    ((PRA.under _ eq.symmEq).eqTrans assumeEq)))))

def pageCredit (first : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src x)))
    (pair₁ : Proof Δ (Batch.Mixed.pairResult k policy g (.unary .succ i)))
    (entry : Proof Δ (Ordinary.entry src.board h)) :
    let mid := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
    Proof Δ (Internal.lower (fst (snd (snd (Pages.page k (header g).budget mid)))) (.numeral 2)) := by
  let N := (header g).budget
  let b := debit src.board
  let mid := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  have len : Proof Δ (Internal.lower (Frame.fuel src.board) (.numeral 5)) :=
    extendBound (.conjRight entry) (Ordinary.liftBy 5 (fitOfGap (zeroAdd (Ordinary.twice (Ordinary.twice h)))))
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (Proof.conjLeft (Proof.conjRight first))))).eqTrans
    ((History.Insertion.control k N src.log b x (level k b x)).eqTrans (controlEq (.refl b)))
  have cost := (Proof.impElim (zeroCases _) (Ordinary.live entry)).eqTrans
    (mapOne .succ (leftField ctl).symmEq)
  have spend := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight pair₁)))))
  have room := Ordinary.spend (Proof.conjLeft spend) (Ordinary.spend cost len)
  have fresh := Cutting.savedCost k N mid (positiveOf (withinPrev (withinPrev room)))
  exact replaceBound (Opening.Birth.pageFuel _ _).symmEq (.refl _)
    (Ordinary.spend (Proof.conjLeft fresh) room)

def establish (pc w c : Term n) (old : Proof Δ (funded log))
    (first : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src x)))
    (pair₁ : Proof Δ (Batch.Mixed.pairResult k policy g (.unary .succ i)))
    (entry : Proof Δ (Ordinary.entry src.board h)) :
    Proof Δ (funded (finalLog k policy g i log pc w c src)) := by
  have left := register k (header g).budget pc (leftHole c)
    (Batch.Mixed.now k policy g (.unary .succ i)) old
    (otherMode (j := 3) (by decide) (Support.Check.savedTag w (width k src.board) (size src.log) c 3) _ _)
  exact register k (header g).budget pc (rightHole c)
    (Batch.Mixed.now k policy g (Ordinary.bump 2 i)) left
    (.impIntro (.impIntro (PRA.under _ (PRA.under _ (positiveOf (withinPrev (pageCredit first pair₁ entry)))))))

end Credit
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
