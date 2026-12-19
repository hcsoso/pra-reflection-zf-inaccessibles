import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossGeometry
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

def transport (ep : Proof Δ (.eq P p)) (eb : Proof Δ (.eq B b))
    (guard : Return.Guards Δ k N p b x y s r a d v c w) :
    Return.Guards Δ k N P B x y s r a d v c w where
  companion := changeMem (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eb))) guard.companion
  key := (mapTwo (Machine.ordinary k) eb (.refl _)).eqTrans guard.key
  marker := (mapTwo (Machine.ordinary k) eb (.refl _)).eqTrans guard.marker
  roof := guard.roof
  past := (mapTwo Lists.lookup ep (.refl _)).eqTrans guard.past
  pivot := guard.pivot
  image := guard.image
  positive := guard.positive
  full := guard.full
  identified := changeMem (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode eb))) guard.identified
  time := guard.time

def landing (k : Nat) (policy : Program 3) (g i : Term n) (ref : Row n) :=
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  Formula.conj (Inputs.passes (Batch.Mixed.check k policy) (.unary .succ i) g)
    (.conj (Batch.Mixed.active k policy g (.unary .succ i))
    (.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade ref.grade) (.eq dst.tape ref.tape)))))

def travel
    (pass : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i g))
    (live : Proof Δ (Batch.Mixed.active k policy g i))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k policy g i)
      (Batch.Mixed.original (issueTravel k (Batch.Mixed.now k policy g i).log
        (Batch.Mixed.now k policy g i).board (Sequence.Journey.addr x y s r) H))))
    (guard : Return.Guards Δ k (header g).budget (Batch.Mixed.now k policy g i).log
      (Batch.Mixed.now k policy g i).board x y s r a d v c w)
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower (Batch.Mixed.now k policy g i).grade H)) :
    Proof Δ (landing k policy g i (History.returned k (Batch.Mixed.now k policy g i)
      x y s r a d v c H)) := by
  let t := Batch.Mixed.reg k policy g i
  have out := travelEq (.refl _) (.refl H) guard
  have ok : Proof Δ (Batch.Mixed.enabled k policy g i) :=
    Batch.Mixed.originalOK (.refl t) cmd (travelOK (src := Batch.Mixed.now k policy g i) (cfg := header g) out guard enough le)
  have eq := (Batch.Mixed.succEq (Δ := Δ) k policy g i).eqTrans
    ((Batch.Mixed.originalEq (.refl t) cmd k (fst g)).eqTrans (Generate.updateEq _ _ _ _))
  have op := (mapOne .pred (Generate.leftField out)).eqTrans (predSucc .one)
  have written := Generate.third eq (liveEq op.symmEq (.succNotZero .zero))
  have data := Generate.rightField (Generate.rightField out)
  have xx := Generate.leftField (Generate.leftField (Generate.leftField data))
  have ss := Generate.leftField (Generate.rightField (Generate.leftField data))
  have yz := Generate.rightField (Generate.leftField (Generate.leftField data))
  have idx := Generate.rightField (Generate.rightField (Generate.leftField data))
  have address := mapTwo .pairCode xx (mapTwo .pairCode yz (mapTwo .pairCode ss idx))
  have tape := (Generate.rightField (Generate.rightField (Generate.rightField (Generate.rightField written)))).eqTrans
    (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) address))
  have key := Generate.leftField (Generate.leftField (Generate.rightField data))
  have marker := Generate.rightField (Generate.leftField (Generate.rightField data))
  have page := Generate.leftField (Generate.rightField (Generate.rightField data))
  have pivot := Generate.leftField (Generate.rightField (Generate.rightField (Generate.rightField data)))
  have args := mapTwo .pairCode key (mapTwo .pairCode marker
    (mapTwo .pairCode pivot (mapTwo .pairCode idx yz)))
  have row := Generate.leftField (Generate.leftField written)
  have gradeEq := Generate.leftField (Generate.rightField (Generate.rightField (Generate.rightField written)))
  exact .conjIntro ((Inputs.yes (Batch.Mixed.give ok)).eqTrans pass)
    (.conjIntro (.conjLeft (Batch.Mixed.advanceSafe live ok))
    (.conjIntro (Generate.leftField row)
    (.conjIntro ((Generate.rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) page (.refl _) args))
    (.conjIntro (gradeEq.eqTrans (Generate.leftField (Generate.rightField out))) tape))))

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
