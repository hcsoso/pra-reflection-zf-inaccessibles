import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyBounds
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
open Prefix.Check (paged)
open Ledger (point)
open Seal (check loc atImage)
variable {ar : Term n}

def moveLoc (u q : Term n) (old : Proof Δ (loc (paged ar k b) l r a d))
    (left : Proof Δ (Internal.lower l (.numeral k)))
    (right : Proof Δ (Internal.lower r (.numeral k))) :
    let dst := Paste.state k ar u b q
    let L := movedPoint k ar u b q l
    let R := movedPoint k ar u b q r
    Proof Δ (.conj (loc dst (Merge.image k u l) (Merge.image k u r) L R)
      (.conj (.eq (Travel.stamp R) (Travel.stamp d))
        (.eq (Travel.history R) (translated k u (Travel.history d))))) := by
  have h := Seal.readLoc old
  have key := project u q h.key left
  have mark := project u q h.mark right
  have keyInfo := Proof.conjRight key
  have markInfo := Proof.conjRight mark
  have hist := Proof.conjRight (Proof.conjRight keyInfo)
  have tail := Proof.conjRight (Proof.conjRight markInfo)
  have past := (mapTwo (Lists.transform (Machine.Trip.shift k)) h.shape.last (.refl (Merge.count u))).eqTrans
    ((Ledger.Minimum.snocLaw _).prove (Ledger.Minimum.snocRules _) (Travel.history a) l (Merge.count u))
  have edge := tail.eqTrans (past.eqTrans (mapTwo Arithmetic.Program.Batch.extend (.refl _) hist.symmEq))
  exact .conjIntro (.conjIntro (.conjLeft key) (.conjIntro (.conjLeft mark)
    (.conjIntro ((Proof.conjLeft keyInfo).eqTrans h.shape.keyRoof)
      (.conjIntro ((Proof.conjLeft markInfo).eqTrans h.shape.markRoof) edge)))) (.conjRight markInfo)

def moveImage (v a d pivot h z : Term n)
    (hist : Proof Δ (.eq (Travel.history D) (translated k v (Travel.history B))))
    (old : Proof Δ (atImage (paged ar k b) B i x)) :
    Proof Δ (atImage (Paste.state k ar v b (Travel.fields a d pivot h z)) D i (Merge.image k v x)) :=
  Seal.witness ((mapTwo Lists.lookup hist (.refl _)).eqTrans (Merge.savedSlot k v (.conjLeft old)))
    (Nested.Right.Atoms.same v a d pivot h z (.conjRight old))

def copy (v a d pivot h z : Term n)
    (old : Proof Δ (strong k (paged ar k b) tape bound x y e)) :
    Proof Δ (strong k (Paste.state k ar v b (Travel.fields a d pivot h z)) tape bound
      (Merge.image k v x) (Merge.image k v y) (.binary sendCode e (Merge.count v))) := by
  have verified := Proof.conjLeft old
  have left := Proof.conjLeft (Proof.conjRight old)
  have right := Proof.conjRight (Proof.conjRight old)
  have eq := remap v (Proof.conjLeft verified) left right
  have moved := moveLoc v (Travel.fields a d pivot h z) (Proof.conjLeft (Proof.conjRight verified)) left right
  have data := Proof.conjRight (Proof.conjRight verified)
  have hist := Proof.conjRight (Proof.conjRight moved)
  exact .conjIntro (Seal.pack eq (.conjLeft moved)
    (.conjIntro (moveImage v a d pivot h z hist (.conjLeft (.conjLeft data)))
      (moveImage v a d pivot h z hist (.conjRight (.conjLeft data))))
    (Seal.reticket (Proof.conjLeft (Proof.conjRight moved)).symmEq (.refl _) (.conjRight data)))
    (bounds eq (raiseIndex v left) (raiseIndex v right))

def law (k : Nat) (ar b tape bound x y e v a d pivot h z : Term n) :=
  Formula.imp (strong k (paged ar k b) tape bound x y e)
    (strong k (Paste.state k ar v b (Travel.fields a d pivot h z)) tape bound
      (Merge.image k v x) (Merge.image k v y) (.binary sendCode e (Merge.count v)))

def copyInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (copy _ _ _ _ _ _ (.logical (.premise .zero)))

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
