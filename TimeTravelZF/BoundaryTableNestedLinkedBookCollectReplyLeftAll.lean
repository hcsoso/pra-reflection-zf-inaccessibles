import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftLaw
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

namespace ReserveCheck
namespace Transport
open Nested.Right
open Annotation (consEq)
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (pointer details)
open ProofTree.Path (pick gap useLeft useRight)

def extendTree (ih : Proof Δ (prior k p b v (Travel.fields a d pivot h z) c))
    (old : Proof Δ (protectedTree k p b y f x c)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have ops := Proof.conjRight (Parametric.read old)
  refine stepAt a d pivot h z v old
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (.conjLeft (PRA.under P ops)) assumeEq)
    exact .conjIntro
      (childAt (PRA.under P ih) (PRA.under P left) (.conjLeft kids))
      (childAt (PRA.under P ih) (PRA.under P right) (.conjRight kids))
  · let P := Formula.eq (hd f) (.numeral 10)
    have child := Proof.impElim (.conjLeft (.conjRight (PRA.under P ops))) assumeEq
    exact childAt (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight child))
  · let P := Formula.eq (hd f) (.numeral 11)
    have child := Proof.impElim (.conjRight (.conjRight (PRA.under P ops))) assumeEq
    exact childAt (PRA.under P ih) (PRA.under P left) (.conjRight child)

def advanceScan (ih : Proof Δ (prior k p b v (Travel.fields a d pivot h z) i)) :
    Proof Δ (prior k p b v (Travel.fields a d pivot h z) (.unary .succ i)) := by
  let q := Travel.fields a d pivot h z
  let P := protectedTree k p b (owner i) (form i) (proofAt i) i
  have src : Proof (P :: Δ) P := .logical (.premise .zero)
  have lawAt : Proof Δ (claim k p b v q i) :=
    .impIntro (extendTree (PRA.under P ih) src)
  rw [← substClaim] at lawAt
  exact (Inputs.yes ((scanEq _ _ _ _ _ _).eqTrans ((Test.correct _ (isFree k)).give lawAt))).eqTrans ih

def completeScan (k : Nat) (p b v a d pivot h z i : Term n) :
    Proof Δ (prior k p b v (Travel.fields a d pivot h z) i) := by
  let e := ProofTree.config p b v (Travel.fields a d pivot h z)
  let A := Inputs.passes (scan k) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (scan k) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = ProofTree.config (rise p) (rise b)
          (rise v) (Travel.fields (rise a) (rise d) (rise pivot) (rise h) (rise z)) := by
        simp only [e,ProofTree.config,Travel.fields,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advanceScan (i := .var 0) assumeEq)
  unfold prior Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok

def copyTree (v a d pivot h z : Term n)
    (old : Proof Δ (protectedTree k p b y f x c)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c)) :=
  childAt (completeScan k p b v a d pivot h z (.unary .succ c)) (withinSelf _) old


def copyLaw (k : Nat) (p b v a d pivot h z y f x c : Term n) :=
  let q := Travel.fields a d pivot h z
  Formula.imp (protectedTree k p b y f x c)
    (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c))

def copyTreeInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (copyLaw k (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (copyTree _ _ _ _ _ _ (.logical (.premise .zero)))

end Transport
end ReserveCheck

end Left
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
