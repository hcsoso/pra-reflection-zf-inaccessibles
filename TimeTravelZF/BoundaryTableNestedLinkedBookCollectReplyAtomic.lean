import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyTransport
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
open Nested.Right
variable {ar : Term n}

def entry (k : Nat) (labels tape bound s w f x : Term n) :=
  let i := Facts.pt w (lhs f)
  let j := Facts.pt w (rhs f)
  Formula.imp (.eq (hd f) .one)
    (.imp (.eq (Ledger.flagAt s j) .zero)
      (.imp (.eq (hd (Ledger.nameAt labels s j)) .one) (strong k s tape bound i j x)))

def forget (h : Proof Δ (entry k labels tape bound s w f x)) :
    Proof Δ (Seal.entry labels tape bound s w f x) := by
  let P := Formula.eq (hd f) .one
  have src := Proof.impElim (PRA.under P h) assumeEq
  exact .impIntro (Seal.mapAt (.refl _) (.refl _) src (fun h => .conjLeft h))

def change (left : Proof Δ (.eq i a)) (right : Proof Δ (.eq j d)) (eq : Proof Δ (.eq e f))
    (old : Proof Δ (strong k s tape bound i j e)) :
    Proof Δ (strong k s tape bound a d f) := by
  have data := Proof.conjRight old
  have tl₀ := tailEqOf eq
  exact .conjIntro (Seal.reindex left right eq (.conjLeft old))
    (.conjIntro (replaceBound (mapOne .leftCode tl₀) (.refl _) (.conjLeft data))
      (replaceBound (mapOne .leftCode (mapOne .rightCode tl₀)) (.refl _) (.conjRight data)))

def atom (v a d pivot h z c i j : Term n)
    (scope : Proof Δ (ObjectWalk.Joint.inScope f g (Env.obj y) m))
    (facts : Proof Δ (Ledger.Facts.entry labels (paged ar k b) y f x))
    (old : Proof Δ (entry k labels tape bound (paged ar k b) y f x)) :
    Proof Δ (entry k labels tape bound (Paste.state k ar v b (Travel.fields a d pivot h z))
      (Nested.Right.moved k v y) f (copiedValue k v f x c i j)) := by
  let P := Formula.eq (hd f) .one
  have src := Proof.impElim (PRA.under P old) assumeEq
  have pos := Proof.conjLeft (Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight facts))) assumeEq)
  have pts := Atoms.both k v (idx := 1) (by decide) (PRA.under P scope) assumeEq
  have rel := Proof.conjRight (Atoms.carried v (Travel.fields a d pivot h z) (Proof.conjRight pts) pos)
  have eq := (Atoms.shift1 k v x c i j (f := f) (Δ := P :: Δ) assumeEq).symmEq
  refine .impIntro (Seal.mapAt (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel)) src ?_)
  intro A B ok
  exact change (PRA.under A (PRA.under B (.conjLeft pts))) (PRA.under A (PRA.under B (.conjRight pts)))
    (PRA.under A (PRA.under B eq)) (copy v a d pivot h z ok)

def atomLaw (k : Nat) (ar labels tape bound b y f g m x v a d pivot h z c i j : Term n) :=
  Formula.imp (ObjectWalk.Joint.inScope f g (Env.obj y) m)
    (.imp (Ledger.Facts.entry labels (paged ar k b) y f x)
      (.imp (entry k labels tape bound (paged ar k b) y f x)
        (entry k labels tape bound (Paste.state k ar v b (Travel.fields a d pivot h z))
          (Nested.Right.moved k v y) f (copiedValue k v f x c i j))))

def atomInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (atomLaw k (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (atom _ _ _ _ _ _ _ _ _ (g := .var 11) (m := .var 10)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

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
