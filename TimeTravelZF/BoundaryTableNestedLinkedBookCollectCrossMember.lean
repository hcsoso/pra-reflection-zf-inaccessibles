import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRoof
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
namespace Answer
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

variable {tape ps : Term n}

def receiverAt (u j ps : Term n) :=
  Env.packed .zero .zero .zero (pair (TreeScan.push u (TreeScan.push j ps)) .zero)

def literal (k : Nat) (N table p b log labels tape u y j ps : Term n) :=
  entry k N table p b log labels tape (Env.extended false (receiverAt u j ps) y) j

def introduce (N table log labels tape u ps : Term n)
    (edge : Proof Δ (boundedEdge (snapshot k p b) y j))
    (flag : Proof Δ (.eq (Ledger.flagAt (snapshot k p b) j) .one)) :
    Proof Δ (literal k N table p b log labels tape u y j ps) := by
  let v := receiverAt u j ps
  have obj := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) v))
  have pt := (Env.readMap obj .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  exact emitRoof N table log labels tape edge flag (firstPoint v y) ((shiftPoint v y .one).eqTrans pt)

def realized (k : Nat) (pol : Program 3) (a i table log labels tape args certs f : Term n) :=
  let g := SourceBudget.input k a
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k pol g m
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 m)
  let v := selectedFrame (selectedKey args certs f)
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  literal k (header g).budget table dst.log dst.board log labels tape
    (lhs x) (witnessAt x) (image k (debit src.board) (rep v)) (argsOf v)

def realize (L tape : Term n)
    (done : Proof Δ (Driver.completed k policy a i (selectedKey args certs f)))
    (exposed : Proof Δ (opened k policy a i table log labels args certs f)) :
    Proof Δ (realized k policy a i table log L tape args certs f) := by
  let g := SourceBudget.input k a
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k policy g m
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 2 m)
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  have ready := Proof.conjLeft done
  have old := land (Proof.conjLeft ready) (Proof.conjLeft (Proof.conjRight ready))
  have hit := Proof.conjLeft (reach .zero done exposed)
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight done))))
  have liveY : Proof Δ (inBoard k src.board (witnessAt x)) :=
    replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _)
      (Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight exposed)))))
  exact introduce _ _ _ _ _ _ _
    (physicalEdge dst.log src.log eq old liveY hit) (copiedFlag dst.log src.log eq old)

def memberLaw (k : Nat) (pol : Program 3) (a i table log labels L tape args certs f : Term n) :=
  Formula.imp (Driver.completed k pol a i (selectedKey args certs f))
    (.imp (opened k pol a i table log labels args certs f)
      (realized k pol a i table log L tape args certs f))

def memberInPRA (k : Nat) (pol : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (memberLaw k pol (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact realize _ _ (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Answer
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
