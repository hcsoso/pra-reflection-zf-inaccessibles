import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRoofPlay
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
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace Common
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)

namespace Endpoints

def rightChange (eq : Proof Δ (.eq g h)) (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (ObjectWalk.check f r h t u) :=
  (mapTwo (paramCourse ObjectWalk.step)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode eq.symmEq (.refl _))) (.refl _)).eqTrans old

def unfoldPair (ok : Proof Δ (ObjectWalk.check (joinCode 9 a b) r g t u)) :
    Proof Δ (.eq g (joinCode 9 (lhs g) (rhs g))) :=
  Cert.exposePair ((Proof.conjLeft (ObjectWalk.expose ok)).symmEq.eqTrans (headEq _ _))

def livePath (C : ObjectWalk.Context Δ u r s .one x y)
    (ok : Proof Δ (ObjectWalk.check (Multi.path i) r g t u)) :
    Proof Δ (validAt (Travel.Birth.count s) (Env.get x i)) := by
  have tag := headEq (Δ := Δ) (.numeral 2) (pair (plus i .one) .zero)
  have h := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (ObjectWalk.expose ok)))))
    (replaceBound (.refl _) tag.symmEq (withinSelf _))
  have suc : Proof Δ (.eq (plus i .one) (.unary .succ i)) :=
    (addSucc i .zero).eqTrans (mapOne .succ (addZero _))
  have slot := ObjectWalk.recast ((ObjectWalk.leftField 2 (plus i .one) .zero).eqTrans suc).symmEq
    (.refl _) (Proof.conjLeft h)
  have free := Proof.impElim (Proof.conjRight (C.take slot)) (incBound (fitOfGap (zeroAdd i)))
  exact replaceBound (.refl _) (mapOne .succ (mapTwo getDefault (.refl x)
    ((subBoth i .zero).eqTrans (subZero _)))) (.conjLeft (.conjRight free))

def both (ok : Proof Δ (ObjectWalk.compare (Multi.commonTarget i j) g s x y)) :
    Proof Δ (.conj (validAt (Travel.Birth.count s) (Env.get x i)) (validAt (Travel.Birth.count s) (Env.get x j))) := by
  let h := joinCode 9 (Multi.path i) (Multi.path j)
  let f := joinCode 9 (tagTerm 3 (.zero : Term n)) h
  have hi := bodySmaller (Δ := Δ) (.numeral 10) f
  have live := positiveOf (extendBound hi (incBound (fitOfGap (zeroAdd _))))
  have C := (ObjectWalk.start s (tagTerm 10 f) x y).bind
    (replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _)) live
  have eq := Cert.Transport.unpackTag
    ((Proof.conjLeft (ObjectWalk.expose ok)).symmEq.eqTrans (headEq _ _))
  have bound := replaceBound (.refl _) eq (withinSelf g)
  have body := ObjectWalk.readObject (withinSelf _) bound (rightChange eq ok)
  have L := Travel.Birth.predLower hi
  have R := Travel.Birth.predLower (extendBound bound (bodySmaller _ _))
  have first := unfoldPair body
  have R' := replaceBound (.refl _) first R
  have more := Proof.conjRight (ObjectWalk.readBoth L R' (rightChange first body))
  have L₂ := extendBound L (extendBound (rightSmaller _ _ _) (withinNext (withinSelf _)))
  have R₂ := extendBound R' (extendBound (rightSmaller _ _ _) (withinNext (withinSelf _)))
  have second := unfoldPair more
  have paths := ObjectWalk.readBoth L₂ (replaceBound (.refl _) second R₂) (rightChange second more)
  exact .conjIntro (livePath C (.conjLeft paths)) (livePath C (.conjRight paths))

def fromDenial (state : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (Exit.neg (Multi.commonTarget i j)))) :
    Proof Δ (.conj (inBoard k b (Facts.pt w i)) (inBoard k b (Facts.pt w j))) := by
  have h := Shelf.fromContext state hit
  have eq := Proof.conjLeft (Proof.conjLeft h)
  have caller := Proof.conjLeft (Proof.conjRight h)
  have walk := ObjectWalk.Reverse.flipValid (Proof.conjRight (Proof.conjRight (Proof.conjRight caller)))
  have pts := both (Proof.conjLeft walk)
  have len := Prefix.Check.countEq (Δ := Δ) (archive k p) k b
  exact .conjIntro
    (replaceBound len (mapOne .succ (mapTwo getDefault eq.symmEq (.refl _))) (.conjLeft pts))
    (replaceBound len (mapOne .succ (mapTwo getDefault eq.symmEq (.refl _))) (.conjRight pts))
end Endpoints

end Common
end Numeric
end Outer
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
