import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossCopy
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftIssue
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
namespace Check
variable {ρ : Program 2}


def denial (h : Proof Δ (Parametric.valid ρ N p s log y (Exit.neg f) x c))
    (eq : Proof Δ (.eq (Cert.pointer c) z)) (ruleAt : Proof Δ (atRecord k (note z) (Shelf.saved z))) :
    Proof Δ (Parametric.valid (test k) .zero .zero s .zero y (Exit.neg f) x c) := by
  have data : Proof Δ (rule k (Exit.neg f) z) := .impIntro (PRA.under _ ruleAt)
  have tag := headEq (Δ := Δ) (.numeral 8) f
  refine Parametric.changeCert (Proof.conjLeft h) (Parametric.make (.conjIntro ?_
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · exact (mapTwo (test k) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))
      (.refl _)).eqTrans (give _ _ data)
  · exact .absurd (.impElim (Anchor.distinct 8 9 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 10 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  · exact .absurd (.impElim (Anchor.distinct 8 11 (by decide)) ((PRA.under _ tag.symmEq).eqTrans assumeEq))

def trigger (pc w : Term n) (src : Row n)
    (hit : Proof Δ (saved k N (Pages.Collect.firstPage k N src) w)) :
    let u := Pages.Collect.firstPage k N src
    let t := specialNote k N src.log (debit src.board) pc w
    Proof Δ (atRecord k t u) := by
  let t := specialNote k N src.log (debit src.board) pc w
  have e := Proof.refl (Δ := Δ) t
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))
  have b := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  have frame := Annotation.head (Annotation.tail b)
  have idx := Annotation.head (Annotation.tail (Annotation.tail e))
  have orig := Series.ordinaryAt (Δ := Δ) (l := 0) (h := 1) k N src.log (debit src.board) .zero (by decide)
  have dotEq := (mapTwo (Machine.ordinary k) (.refl _) idx).eqTrans orig
  exact register (l := .zero) (h := size src.log) (C := Grid.indices (width k (debit src.board)))
    dotEq (changeFrame frame hit)

def issued (hit : Proof Δ (saved k N (Pages.Collect.firstPage k N src) w))
    (old : let t := w
      Proof Δ (Parametric.valid ρ N p s log y (Exit.neg f) (Active.valAt k N v pc t src)
        (Active.retarget k N v q L f pc t y src))) :
    let t := w
    Proof Δ (Parametric.valid (test k) .zero .zero s .zero y (Exit.neg f) (Active.valAt k N v pc t src)
      (Active.retarget k N v q L f pc t y src)) := by
  let t := w
  let c := Active.certAt k N v q L f pc t src
  have e := Path.Retain.samePacket (Δ := Δ) .zero y (Exit.neg f) (Active.valAt k N v pc t src)
    c .zero (Nested.Right.moved k v t) (Exit.neg f)
  have ptr := Annotation.tail (Annotation.tail (Annotation.tail (headEq (Δ := Δ)
    (Cert.header (Exit.neg f) (Active.valAt k N v pc t src) (Nested.Right.moved k v t)
      (Nested.Right.renew k v q (specialNote k N src.log (debit src.board) pc t) (specialRef L f)
        (Env.obj t) (Series.body k N src.log (debit src.board) .zero 1) .zero
        (time k N src.log (debit src.board) .zero 0) (time k N src.log (debit src.board) .zero 1) N
        (Grid.indices (Series.handle k N src.log (debit src.board) .zero 0))
        (Grid.indices (Series.handle k N src.log (debit src.board) .zero 1)))) (pair .zero .zero))))
  exact denial old (e.eqTrans ptr) (pack _ _ _ _ _ _ _ (packet _ _ _ _ _ _ _ _
    (trigger pc w src hit)))

def birthLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let N := (header g).budget
  let t := specialNote k N dst.log (debit dst.board) pc (serviceFrame k src w x)
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (atRecord k t (Pages.Collect.firstPage k N dst)))

def birthInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (birthLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  apply Proof.impIntro
  exact trigger _ _ _ (atIssue (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))

end Check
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
