import TimeTravelZF.BoundaryTableNestedLinkedLookup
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

def identifyPage (old : Proof Δ (ByTable.holds N table (snapshot k src.log src.board) log f x t r w m))
    (reg : Proof Δ (ChoiceBatch.linked k N src.log src.board (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)) :
    Proof Δ (.conj (.eq (Annotation.page t) (Prefix.Check.body k u))
      (.conj (.eq (Travel.history (keyData t)) C) (Internal.lower c (required f)))) := by
  have link := ChoiceBatch.unpack reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjRight val)))
  have key := (Inputs.value live.live.key).symmEq.eqTrans
    (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.key))
  have mark := (Inputs.value live.live.mark).symmEq.eqTrans
    (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.marker))
  have stamp := (mapOne .leftCode (mapOne .rightCode mark)).eqTrans (timeEq _ _ _)
  have page := (Inputs.value live.page).symmEq.eqTrans (Inputs.value
    ((mapTwo Lists.lookup (.refl _) stamp).eqTrans (pageSlot k _ link.past)))
  exact .conjIntro page (.conjIntro (rightField (rightField (rightField key)))
    (replaceBound (leftField (rightField (rightField key))) (.refl _) live.creditBound))

def returnSlot (old : Proof Δ (ByTable.holds N table (snapshot k src.log src.board) log f x t r w m))
    (reg : Proof Δ (ChoiceBatch.linked k N src.log src.board (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D))
    (pages : Proof Δ (.eq dst.log src.log))
    (out : Proof Δ (.eq dst.board (Merge.output k u src.board
      (ChoiceBatch.pasteData N (markDot t) (Annotation.origin t) l A B c C D))))
    (lt : Proof Δ (Inputs.inRange (Env.obj w) j)) :
    Proof Δ (Travel.Agreement.agrees (snapshot k dst.log dst.board)
      (Env.get (Env.obj w) j) (Merge.image k u (Env.get m j))) := by
  let q := ChoiceBatch.pasteData N (markDot t) (Annotation.origin t) l A B c C D
  have id := identifyPage old reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjRight val)))
  have ready := Proof.conjRight (.conjRight (.conjRight (.conjRight old)))
  have rows := Proof.conjLeft ready
  have selected := Rows.selected (Proof.conjRight rows) lt
  have slot := (mapTwo Lists.lookup (Proof.conjLeft (Proof.conjRight id)).symmEq (.refl _)).eqTrans selected
  have earlier := replaceBound live.live.shape.length (.refl _) (Grid.inside selected)
  have data := Rows.read (Proof.conjLeft rows) lt
  have bounds := Proof.conjRight (.conjRight data)
  have len := (mapOne Lists.size (mapOne .leftCode (Proof.conjLeft id))).eqTrans
    (pageSize (pairFields.left _ _))
  have left := replaceBound len (.refl _) (Proof.conjLeft bounds)
  have right := replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _)
    (Proof.conjLeft (.conjRight (.conjRight bounds)))
  have lhs := Reserve.entry l A N (Travel.Agreement.rangeSlot earlier)
  have rhs := Reserve.entry l A c slot
  have hit := viaParameter (dot l .one B c D) (Annotation.origin t) (markDot t) left right lhs rhs
  exact changeAgreement (Paste.viewEq k pages out)
    (joinedAgreement (q := q) _ left right hit)

def returnRows (old : Proof Δ (ByTable.holds N table (snapshot k src.log src.board) log f x t r w m))
    (reg : Proof Δ (ChoiceBatch.linked k N src.log src.board (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D))
    (pages : Proof Δ (.eq dst.log src.log))
    (out : Proof Δ (.eq dst.board (Merge.output k u src.board
      (ChoiceBatch.pasteData N (markDot t) (Annotation.origin t) l A B c C D)))) :
    Proof Δ (Rows.done (snapshot k dst.log dst.board) (Env.obj w) (Env.obj w) (translated k u m)) := by
  have ready := Proof.conjRight (.conjRight (.conjRight (.conjRight old)))
  have pending := Proof.conjLeft (Proof.conjLeft ready)
  have len := Proof.conjLeft (.conjRight pending)
  have moved := (View.mappedSize (Δ := Δ) (Machine.Trip.shift k) m (Merge.count u)).eqTrans len
  refine Inputs.build (.refl _) moved (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _)
    (Inputs.value (savedSlot k u (Inputs.available (replaceBound (PRA.under _ len.symmEq) (.refl _) assumeEq)))).symmEq
    (Rows.encode (returnSlot (PRA.under _ old) (PRA.under _ reg) (PRA.under _ pages) (PRA.under _ out) assumeEq))


def locate (old : Proof Δ (ByTable.holds N table (snapshot k src.log src.board) log f x t r w m))
    (reg : Proof Δ (ChoiceBatch.linked k N src.log src.board (keyDot t) (markDot t)
      u (Annotation.origin t) l A B c C D))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (hit : Proof Δ (pointsTo L (size L) f t r))
    (pages : Proof Δ (.eq dst.log src.log)) :
    Proof Δ (.eq (Saved.board dst.log L (Links.number r)) u) := by
  have link := ChoiceBatch.unpack reg
  have page := Proof.conjLeft (identifyPage (src := src) old reg)
  have ds := (mapOne .leftCode page).eqTrans (pairFields.left _ _)
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjRight val)))
  have pivot := (Inputs.value live.origin).symmEq.eqTrans (Inputs.value (readRoof ds link.pivot))
  have stamp := leftField (rightField pivot)
  have slot := (Saved.indexEq hit).eqTrans ((mapOne .succ stamp).eqTrans clock.symmEq)
  exact (mapTwo getDefault pages slot).eqTrans (Inputs.value link.past)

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
