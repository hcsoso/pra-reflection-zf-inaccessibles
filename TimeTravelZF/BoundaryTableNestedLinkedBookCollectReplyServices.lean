import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplySend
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

namespace Credit
open Ledger.Minimum (savedFrame)

def plainFrame (r : Term n) (paid : Proof Δ (funded log))
    (eq : Proof Δ (.eq (Support.Check.which w) .zero))
    (x z j b c u v pc l deps : Term n) :
    Proof Δ (funded (OrdinaryCall.append log (Annotation.encode x z j b c u v pc l w deps) r)) := by
  let t := Annotation.encode x z j b c u v pc l w deps
  have e := Annotation.head ((Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t)))))))))))
  have tag := (mapOne .leftCode (mapOne .pred (mapOne .leftCode e))).eqTrans eq
  exact add paid (otherMode (j := 0) (by decide) tag _ _) r

def regular (k : Nat) (N a y xs f ctx : Term n) (src : Row n)
    (paid : Proof Δ (funded log)) :
    Proof Δ (funded (Cutting.extended k N .zero f .zero log (Seal.Regular.frame a y) xs ctx src)) := by
  have kind : Proof Δ (.eq (fst (Seal.Regular.frame a y)) .one) := pairFields.left _ _
  have tag := (mapOne .leftCode ((mapOne .pred kind).eqTrans (predSucc .zero))).eqTrans leftZero
  exact plainFrame _ paid (w := Seal.Regular.frame a y) tag _ _ _ _ _ _ _ _ _ _

def least (k : Nat) (A : Aux.F) (N p b w i xs : Term n)
    (paid : Proof Δ (funded log)) :
    Proof Δ (funded (Service.Least.Initial.nextLog k A N p b log w i xs)) := by
  have kind : Proof Δ (.eq (fst (savedFrame i w)) (.numeral 2)) := pairFields.left _ _
  have base : Proof Δ (.eq (pair .zero .zero) .zero) :=
    (PairRange.low (withinSelf .zero)).eqTrans
      ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
  have e := (PairRange.diagonal (Δ := Δ) .zero).eqTrans (mapOne .succ base)
  have head := (mapOne .pred kind).eqTrans ((predSucc .one).eqTrans e.symmEq)
  have tag := (mapOne .leftCode head).eqTrans (pairFields.left _ _)
  exact plainFrame _ paid (w := savedFrame i w) tag _ _ _ _ _ _ _ _ _ _

def collect (k : Nat) (N pc w x : Term n) (src dst : Row n)
    (paid : Proof Δ (funded log)) :
    Proof Δ (funded (serviceLog k N log pc w x src dst)) := by
  have tag := Support.Check.savedTag (Δ := Δ) w (Ordinary.bump 2 (width k src.board))
    (Ordinary.bump 2 (size src.log)) (pair (firstArg x) (matrixAt x)) 5
  exact register k N pc (colHole (firstArg x) (matrixAt x)) dst paid
    (otherMode (j := 5) (by decide) tag _ _)

def servicesLaw (k : Nat) (A : Aux.F) (policy : Program 3)
    (g i j log w x pc xs f ctx : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g j
  let N := (header g).budget
  Formula.imp (funded log)
    (.conj (funded (Cutting.extended k N .zero f .zero log (Seal.Regular.frame w x) xs ctx src))
      (.conj (funded (Service.Least.Initial.nextLog k A N src.log src.board log w i xs))
        (funded (serviceLog k N log pc w x src dst))))

def servicesInPRA (k : Nat) (A : Aux.F) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (servicesLaw k A policy (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  exact .conjIntro (regular k _ _ _ _ _ _ _ (.logical (.premise .zero)))
    (.conjIntro (least k A _ _ _ _ _ _ (.logical (.premise .zero)))
      (collect k _ _ _ _ _ _ (.logical (.premise .zero))))

end Credit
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
