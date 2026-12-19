import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossVault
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
open Reindex

namespace Scan
variable {G X Y : Term n}

def transportRows {op : Program 2} (es : Proof Δ (.eq t s)) (eg : Proof Δ (.eq G ctx))
    (ex : Proof Δ (.eq X xs)) (ec : Proof Δ (.eq C cs))
    (old : Proof Δ (Inputs.aligned op s ctx xs cs)) :
    Proof Δ (Inputs.aligned op t G X C) := by
  have len := mapOne Lists.size eg
  have eq := mapTwo .pairCode es (mapTwo .pairCode eg (mapTwo .pairCode ex ec))
  exact .conjIntro (((mapOne Lists.size ex).eqTrans (.conjLeft old)).eqTrans len.symmEq)
    (.conjIntro (((mapOne Lists.size ec).eqTrans (.conjLeft (.conjRight old))).eqTrans len.symmEq)
      ((mapTwo (Inputs.check (Inputs.inspect op)) len eq).eqTrans (.conjRight (.conjRight old))))

def retag (es : Proof Δ (.eq t s)) (ey : Proof Δ (.eq Y y)) (eg : Proof Δ (.eq G ctx))
    (ex : Proof Δ (.eq X xs)) (ec : Proof Δ (.eq C cs))
    (old : Proof Δ (checked k labels tape s y ctx xs cs)) :
    Proof Δ (checked k labels tape t Y G X C) := by
  have mobile := mapTwo .pairCode (Proof.refl (pair labels tape))
    (mapTwo .pairCode (.refl (size tape)) es)
  have cfg := mapTwo .pairCode (Proof.refl .zero)
    (mapTwo .pairCode (.refl .zero) (mapTwo .pairCode es (.refl .zero)))
  have base := mapTwo .pairCode cfg ey
  exact .conjIntro (transportRows mobile eg ex ec (.conjLeft old))
    (.conjIntro (transportRows base eg ex ec (.conjLeft (.conjRight old)))
      (transportRows base eg ex ec (.conjRight (.conjRight old))))

def stored (k : Nat) (labels tape p log shelf z : Term n) :=
  checked k labels tape (snapshot k p (Saved.board p log (address z))) (Annotation.frame (note z))
    (savedCtx z) (savedXs z) (savedTrees shelf z)

def lookup (old : Proof Δ (holds k labels tape p log shelf))
    (hit : Proof Δ (Travel.slot log (address z) (Links.target (note z) (refAt (fst z))))) :
    Proof Δ (stored k labels tape p log shelf z) := by
  have row := read old (Grid.inside hit)
  have eq := Store.fieldsAt (Inputs.value hit)
  exact retag (.refl _) (Proof.conjLeft eq).symmEq (Proof.conjLeft (Proof.conjRight eq)).symmEq
    (Proof.conjRight (Proof.conjRight eq)).symmEq (.refl _) row

def write (hit : Proof Δ (.eq (Env.get log j) a))
    (pos : Proof Δ (.eq (Env.get shelf j) cs))
    (old : Proof Δ (checked k labels tape (snapshot k p (Env.get p (Saved.index a))) (Store.frameOf a) (ctxOf a) (xsOf a) cs)) :
    Proof Δ (condition k labels tape p log shelf j) := by
  have eq := Saved.indexCongr hit
  have ent := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode hit)))
  have data := mapOne .rightCode ent
  have site := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode hit))
  have frame := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode site)))
  exact retag (Paste.viewEq k (.refl _) (mapTwo getDefault (.refl _) eq))
    frame (mapOne .leftCode data) (mapOne .leftCode (mapOne .rightCode data)) pos old

def keep (a cs : Term n) (len : Proof Δ (.eq (size shelf) (size log)))
    (old : Proof Δ (holds k labels tape p log shelf)) (lt : Proof Δ (Inputs.inRange log j)) :
    Proof Δ (condition k labels tape p (Travel.snoc log a) (Travel.snoc shelf cs) j) :=
  write (Inputs.value (Travel.Birth.keep a (Inputs.available lt)))
    (Inputs.value (Travel.Birth.keep cs (Inputs.available (replaceBound len.symmEq (.refl _) lt)))) (read old lt)

def append (len : Proof Δ (.eq (size shelf) (size log)))
    (old : Proof Δ (holds k labels tape p log shelf))
    (tail : Proof Δ (checked k labels tape (snapshot k p (Env.get p (Saved.index a))) (Store.frameOf a) (ctxOf a) (xsOf a) cs)) :
    Proof Δ (holds k labels tape p (Travel.snoc log a) (Travel.snoc shelf cs)) := by
  have prior : Proof Δ (Inputs.passes (test k) (size log)
      (Store.params labels tape p (Travel.snoc log a) (Travel.snoc shelf cs))) :=
    Inputs.certify (.impIntro (accept (keep a cs (PRA.under _ len) (PRA.under _ old) assumeEq)))
  have atEnd := (mapTwo getDefault (Proof.refl (Travel.snoc shelf cs)) len.symmEq).eqTrans
    (Inputs.value (Travel.Birth.last shelf cs))
  have last := write (Inputs.value (Travel.Birth.last log a)) atEnd tail
  exact (mapTwo (Inputs.check (test k)) (Travel.Birth.length log a) (.refl _)).eqTrans
    ((Inputs.yes (accept last)).eqTrans prior)

end Scan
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
