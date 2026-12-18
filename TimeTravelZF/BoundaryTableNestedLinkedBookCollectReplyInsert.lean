import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyTree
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

def firstPoint (w u : Term n) :
    Proof Δ (.eq (Facts.pt (Env.extended false w u) .zero) u) :=
  (mapTwo getDefault (Proof.conjLeft (Env.extendEq false w u)) (.refl _)).eqTrans (Env.first _ _)

def shiftPoint (w u j : Term n) :
    Proof Δ (.eq (Facts.pt (Env.extended false w u) (.unary .succ j)) (Facts.pt w j)) :=
  (mapTwo getDefault (Proof.conjLeft (Env.extendEq false w u)) (.refl _)).eqTrans (Env.next _ _ _)

def edge (ok : Proof Δ (certified k N table p b log labels (Env.extended false w u)
    (joinCode 2 .zero .one) x c)) :
    Proof Δ (boundedEdge (snapshot k p b) u (Facts.pt w .zero)) := by
  have data := Head.read (Proof.conjLeft ok) (Proof.conjLeft (Proof.conjLeft (Proof.conjRight ok)))
  let v := Env.extended false w u
  have l := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj v))
    (ProofTree.leftField 2 .zero .one)).eqTrans (firstPoint w u)
  have r := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj v))
    (ProofTree.rightField 2 .zero .one)).eqTrans (shiftPoint w u .zero)
  have atRoot := Ledger.Physical.reindex l r (Proof.conjLeft data)
  exact .impElim (.conjRight (.conjRight atRoot)) (headEq _ _)

def leftAnswer (k : Nat) (N table p b log labels w F x c : Term n) :=
  let u := lhs x
  let v := Env.extended false w u
  let s := snapshot k p b
  Formula.conj (Travel.Agreement.agrees s u u)
    (.conj (Service.Regular.membership labels s u (Facts.pt w .zero) (lhs (rhs x)))
      (certified k N table p b log labels v (Exit.neg (insMatrix F)) (rhs (rhs x)) (rhs (lhs c))))

def left (ok : Proof Δ (certified k N table p b log labels w (leftHole F) x c)) :
    Proof Δ (leftAnswer k N table p b log labels w F x c) := by
  have obj := witness ok
  have kids := split (Proof.conjRight obj)
  have h := Proof.conjLeft kids
  exact .conjIntro (.conjLeft obj) (.conjIntro
    (Service.Regular.literal (.conjLeft h) (.conjLeft (.conjRight h))
      (firstPoint _ _) (shiftPoint _ _ .zero)) (.conjRight kids))

def rightAnswer (k : Nat) (N table p b log labels w F x c : Term n) :=
  let u := lhs x
  let v := Env.extended false w u
  let s := snapshot k p b
  Formula.conj (Travel.Agreement.agrees s u u)
    (.conj (boundedEdge s u (Facts.pt w .zero))
      (.conj (certified k N table p b log labels v (insMatrix F) (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
        (certified k N table p b log labels v (Exit.neg (joinCode 1 .zero .one))
          (rhs (rhs (rhs x))) (rhs (rhs (lhs c))))))

def right (ok : Proof Δ (certified k N table p b log labels w (rightHole F) x c)) :
    Proof Δ (rightAnswer k N table p b log labels w F x c) := by
  have obj := witness ok
  have kids := split (Proof.conjRight obj)
  exact .conjIntro (.conjLeft obj) (.conjIntro (edge (.conjLeft kids)) (split (.conjRight kids)))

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
