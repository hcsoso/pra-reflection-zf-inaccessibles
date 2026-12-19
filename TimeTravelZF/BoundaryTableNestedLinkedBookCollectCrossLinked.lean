import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossPlay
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
open Support.Check (rep)

def selectedFrame (z : Term n) := Annotation.frame (note z)

def afterLink (link : Proof Δ (Selected.linked k policy (SourceBudget.input k a) i z))
    (old : Proof Δ (reserved k (header (SourceBudget.input k a)).budget z))
    (cmd : Proof Δ (route k policy (SourceBudget.input k a) (.unary .succ i) (selectedFrame z) .one)) :
    Proof Δ (result k policy (SourceBudget.input k a) (.unary .succ i) (selectedFrame z) .one) := by
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight link))))
  exact play (.conjLeft link) (.conjLeft (.conjRight link)) (land link old) cmd
    (replaceBound (readRoot k (.unary (SourceBudget.fuel k) a) a).budget.symmEq (.refl _)
      (Ordinary.liftBy 2 (fitOfGap (zeroAdd _))))
    (replaceBound grade.symmEq (.refl _) (withinSelf _))

def arrived (k : Nat) (b u w x y f : Term n) :=
  Formula.conj (mem (down b) (pair y (image k (debit u) (rep w))))
    (.conj (Return.same b x (image k (debit u) x)) (Return.same b f (image k (debit u) f)))

def transfer (eq : Proof Δ (.eq B (joined k N p b w)))
    (old : Proof Δ (saved k N b w))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k p b)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) x (Support.Check.chosen w)))
    (hy : Proof Δ (inBoard k b y))
    (cap : Proof Δ (Internal.lower (.numeral k) (level k b y)))
    (lt : Proof Δ (Internal.lower (prior w) (.unary .succ f))) :
    Proof Δ (arrived k B b w x y f) := by
  have graph := mapOne .leftCode (mapOne .rightCode eq)
  have same := mapOne .leftCode graph
  exact .conjIntro (changeMem (mapOne .rightCode graph) (covers p old hy cap))
    (.conjIntro (changeMem same (agreeInput old closed edge)) (changeMem same (agreeParameter p old lt)))

def linkedLaw (k : Nat) (policy : Program 3) (a i z x y f : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let src := Batch.Mixed.now k policy g j
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 2 j)
  let w := selectedFrame z
  Formula.imp (Selected.linked k policy g i z)
    (.imp (reserved k (header g).budget z)
    (.imp (route k policy g j w .one)
    (.imp (Ledger.Floyd.boardClosed (snapshot k src.log src.board))
    (.imp (boundedEdge (snapshot k src.log src.board) x (Support.Check.chosen w))
    (.imp (inBoard k src.board y)
    (.imp (Internal.lower (prior w) (.unary .succ f))
      (.conj (result k policy g j w .one) (arrived k dst.board src.board w x y f))))))))

def linkedProof (a i z x y f : Term n) :
    Proof Δ (linkedLaw k policy a i z x y f) := by
  repeat apply Proof.impIntro
  apply Proof.conjIntro
  · exact afterLink (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
          (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  · let g := SourceBudget.input k a
    let j := Term.unary .succ i
    let src := Batch.Mixed.now k policy g j
    let w := selectedFrame z
    apply transfer (N := (header g).budget) (p := src.log)
    · exact .conjLeft (.conjRight (.conjRight (.conjRight (afterLink (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
            (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
            (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))))))
    · exact land (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
          (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    · exact     (.logical (.premise (.succ (.succ (.succ .zero)))))
    · exact     (.logical (.premise (.succ (.succ .zero))))
    · exact     (.logical (.premise (.succ .zero)))
    · exact Capped.limitAt (Proof.conjLeft (show Proof _ (Selected.linked k policy g i z) from
        (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.logical (.premise (.succ .zero)))
    · exact .logical (.premise .zero)

def linkedInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (linkedLaw k policy (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  exact linkedProof _ _ _ _ _ _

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
