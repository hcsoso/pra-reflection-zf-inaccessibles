import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastAdmit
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

namespace Service
namespace Least
namespace Drawing
open Ledger.Minimum (savedFrame question)
open Initial (memo newLog)

def stored (k : Nat) (N table p labels log shelf : Term n) :=
  Formula.conj (Store.holds k N table p log shelf)
    (.conj (Book.holds k labels p log shelf) (Deep.Saved.valid log shelf))

/-- Save the context on the exact page just before the marker. -/
def stash (A : Aux.F) (x z a d : Term n)
    (slot : Proof Δ (Travel.slot p d u))
    (clock : Proof Δ (.eq d (.unary .succ a)))
    (prior : Proof Δ (stored k N table p labels log shelf))
    (rows : Proof Δ (Synthesis.ready k N table p u log (size log)
      (Minimum.frame w i) (Minimum.contextAt A i) xs cs labels)) :
    let next := newLog k N x z u a d log (savedFrame i w) xs (question A) (Minimum.contextAt A i)
    Proof Δ (stored k N table p labels next (Travel.snoc shelf cs)) := by
  let t := memo k N x z u a d (savedFrame i w) xs
  let r := reference log (question A) (Minimum.contextAt A i) .zero .zero
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have stamp := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (Birth.timeEq _ _ _)
  have pos := (Fresh.indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ stamp).eqTrans clock.symmEq)
  have hit := (mapTwo Lists.lookup (.refl p) pos).eqTrans slot
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have src := Shelf.reframe (Minimum.savedEnv i w) (Proof.conjLeft rows)
  have store := Proof.conjLeft prior
  have both := Proof.conjRight prior
  have checks := Proof.conjRight rows
  refine .conjIntro (Store.appendTarget store (Grid.inside hit)
    (Store.retag (Annotation.head fields) ref (Annotation.tail fields) (.refl _)
      (Store.changeBoard (Inputs.value hit) src))) (.conjIntro ?_ ?_)
  · have view := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
    exact Book.append (.conjLeft store) (.conjLeft both) (Book.retag
      ((Proof.conjLeft (Proof.conjRight view)).eqTrans ref)
      ((Proof.conjRight (Proof.conjRight view)).eqTrans (Annotation.tail fields)) (.refl _)
      (Tail.change (Paste.viewEq k (.refl _) (Inputs.value hit)) (.conjLeft checks)))
  · exact ArithmeticReturn.append (t := t) (r := r) (.conjRight both) (Annotation.head (Proof.refl r))
      (ArithmeticReturn.cast ref (Annotation.tail fields) (.conjRight checks))

def stashAt (A : Aux.F)
    (prior : Proof Δ (stored k N table (Initial.pagesAfter k N p b i) labels log shelf))
    (rows : Proof Δ (Shelf.valid k N table (Series.Dynamic.pagesAt k N p b i) (Initial.pivotAt k N p b i)
      log (size log) (Minimum.frame w i) (Minimum.contextAt A i) xs cs)) :
    Proof Δ (stored k N table (Initial.pagesAfter k N p b i) labels
      (Initial.nextLog k A N p b log w i xs) (Travel.snoc shelf cs)) := by
  have pages := Series.Dynamic.nextPages (Δ := Δ) k N p b i
  have clock := Proof.conjLeft (Batch.Roofs.atTip (Δ := Δ) k N p b i)
  have hit := (mapTwo Lists.lookup pages (.refl _)).eqTrans (Series.pageLast _ _)
  have old := Fresh.moveRows pages (.refl _) (Shelf.page (Initial.pivotAt k N p b i) rows)
  exact stash A _ _ _ _ hit clock prior (Initial.ready A labels old)

end Drawing
end Least
end Service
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
