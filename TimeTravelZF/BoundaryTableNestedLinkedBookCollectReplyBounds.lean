import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLand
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

def ordinary (k : Nat) (e : Term n) :=
  Formula.conj (Internal.lower (lhs e) (.numeral k))
    (Internal.lower (fst (rhs e)) (.numeral k))

def strong (k : Nat) (s tape bound i j e : Term n) :=
  Formula.conj (Seal.check s tape bound i j e) (ordinary k e)

def bounds (eq : Proof Δ (.eq e (Env.frozen 5 l r f)))
    (left : Proof Δ (Internal.lower l (.numeral k)))
    (right : Proof Δ (Internal.lower r (.numeral k))) :
    Proof Δ (ordinary k e) := by
  have pr := (tailEqOf eq).eqTrans (tailEq _ _)
  exact .conjIntro (replaceBound (Annotation.head pr).symmEq (.refl _) left)
    (replaceBound (Annotation.head (Annotation.tail pr)).symmEq (.refl _) right)

def fresh (k : Nat) (b : Term n) : Proof Δ (Internal.lower (width k b) (.numeral k)) :=
  fitOfGap (Permanent.widthEq k b).symmEq

def issue (edge : Proof Δ (boundedEdge (midBoard k N p b) i j))
    (row : Proof Δ (Seal.ticket tape bound (size (Series.logAt k N p b .zero 1)) (Seal.payload i j x))) :
    Proof Δ (strong k (pairBoard k N p b) tape bound i j (pairProof k N p b i j x)) :=
  .conjIntro (sealPair edge row)
    (bounds (l := Series.handle k N p b .zero 0) (r := Series.handle k N p b .zero 1)
      (f := Seal.payload i j x) (.refl _) (fresh _ _) (fresh _ _))

def raiseIndex (u : Term n) (hi : Proof Δ (Internal.lower x (.numeral k))) :
    Proof Δ (Internal.lower (Merge.image k u x) (.numeral k)) :=
  extendBound (fitOfGap ((addComm x (Merge.count u)).eqTrans
    (Permanent.shifted (Merge.count u) hi).symmEq)) hi

def remap (u : Term n) (eq : Proof Δ (.eq e (Env.frozen 5 l r f)))
    (left : Proof Δ (Internal.lower l (.numeral k)))
    (right : Proof Δ (Internal.lower r (.numeral k))) :
    Proof Δ (.eq (.binary sendCode e (Merge.count u))
      (Env.frozen 5 (Merge.image k u l) (Merge.image k u r) f)) :=
  (mapTwo sendCode eq (.refl _)).eqTrans ((Env.sendFrozen 0 _ _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (Permanent.shifted _ left).symmEq
      (mapTwo .pairCode (Permanent.shifted _ right).symmEq (.refl _)))))

def movedPoint (k : Nat) (ar u b q x : Term n) :=
  Ledger.point (Paste.state k ar u b q) (Merge.image k u x)

def project (u q : Term n) (hit : Proof Δ (Travel.slot (dots (paged ar k b)) x a))
    (hi : Proof Δ (Internal.lower x (.numeral k))) :
    let dst := Paste.state k ar u b q
    let z := movedPoint k ar u b q x
    Proof Δ (.conj (Travel.slot (dots dst) (Merge.image k u x) z)
      (.conj (.eq (fst z) (fst a))
        (.conj (.eq (Travel.stamp z) (Travel.stamp a))
          (.eq (Travel.history z) (translated k u (Travel.history a)))))) := by
  have pos := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Grid.inside hit)
  have raw := Merge.actualSlot pos hi
  have shifted := Merge.rightOrdinary u q raw
  have dst := Reserve.moved u q pos
  have old := (Inputs.value hit).symmEq.eqTrans
    ((Prefix.Check.read ar pos).eqTrans (Projection.hasDot raw))
  have now := (Prefix.Check.read ar dst).eqTrans (Projection.hasDot shifted)
  have rel := Paste.Evidence.same ar u q pos
  have carry := Identity.Picture.carried (Δ := Δ) k u q (Env.get (fst b) (.binary .sub x (.numeral k)))
  have hist := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode now))).eqTrans
    ((Identity.Picture.histAt _).symmEq.eqTrans ((Proof.conjRight carry).eqTrans
      (mapTwo (Machine.Trip.slots k) ((Identity.Picture.histAt _).eqTrans
        (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode old.symmEq)))) (.refl _))))
  have stamp := (mapOne .leftCode (mapOne .rightCode now)).eqTrans
    ((Identity.Picture.tickAt _).symmEq.eqTrans ((Proof.conjLeft carry).eqTrans
      ((Identity.Picture.tickAt _).eqTrans (mapOne .leftCode (mapOne .rightCode old.symmEq)))))
  exact .conjIntro (Inputs.available (Prefix.Check.live ar dst))
    (.conjIntro ((Proof.conjLeft rel).symmEq.eqTrans (mapOne .leftCode (Inputs.value hit)))
      (.conjIntro stamp hist))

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
