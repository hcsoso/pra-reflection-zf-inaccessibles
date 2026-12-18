import TimeTravelZF.BoundaryTableNestedLinkedBookHeight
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

namespace Shapes

def mismatch {i j : Nat} (ne : i ≠ j)
    (eq : Proof Δ (compatible (tagTerm i f) (tagTerm j g))) :
    Proof Δ .falsum :=
  .impElim (Anchor.distinct i j ne) ((headEq _ _).symmEq.eqTrans
    ((Proof.conjLeft (Links.weak eq)).eqTrans (headEq _ _)))

def rewriteSource (eq : Proof Δ (.eq f a)) (same : Proof Δ (compatible f (targetAt x))) :
    Proof Δ (compatible a (tagTerm 10
      (joinCode 9 (joinCode 2 (plus (firstArg x) .one) .zero)
        (joinCode 9 (joinCode 2 .zero (plus (secondArg x) .one))
          (joinCode 9 (Exit.neg (leftHole (bodyArg x))) (Exit.neg (rightHole (bodyArg x)))))))) :=
  Links.join (Links.formulaEq eq.symmEq)
    (Links.join same (Links.formulaEq (Support.Check.Origin.insertKey _ _ _)))

def membership (same : Proof Δ (compatible f (targetAt x)))
    (eq : Proof Δ (.eq f (tagTerm 10 (joinCode 9 (joinCode 1 i j) h)))) :
    Proof Δ .falsum :=
  mismatch (i := 1) (j := 2) (by decide)
    (.conjLeft (Cert.ordered (Signature.unbind (rewriteSource eq same))))

def second (same : Proof Δ (compatible f (targetAt x)))
    (eq : Proof Δ (.eq f (rightHole c))) : Proof Δ .falsum := by
  have outer := Cert.ordered (Signature.unbind (rewriteSource eq same))
  have inner := Cert.ordered (Proof.conjRight outer)
  exact mismatch (i := 8) (j := 9) (by decide) (Proof.conjRight inner)

def noMinimum (L : List Aux.F) (same : Proof Δ (compatible (sourceF r) (targetAt x)))
    (hit : Proof Δ (Transfer.Dest.minimum t r L)) : Proof Δ .falsum := by
  match L with
  | [] => exact hit
  | A :: tail =>
    have no : Proof Δ (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)).neg :=
      .impIntro (mismatch (i := 11) (j := 10) (by decide)
        (rewriteSource (.conjLeft (.logical (.premise .zero))) (PRA.under _ same)))
    exact noMinimum tail same (.impElim hit no)

def noSet (same : Proof Δ (compatible (sourceF r) (targetAt x)))
    (opt : Proof Δ (Safe.options N s labels t r)) : Proof Δ .falsum := by
  have left : Proof Δ (Safe.insertion false N s labels t r).neg := by
    let P := Safe.insertion false N s labels t r
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have data := Proof.conjRight (Proof.conjRight h)
    exact .impIntro (membership (PRA.under P same) (.conjLeft (.conjLeft (.conjRight data))))
  have right : Proof Δ (Safe.insertion true N s labels t r).neg := by
    let P := Safe.insertion true N s labels t r
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have data := Proof.conjRight (Proof.conjRight h)
    exact .impIntro (second (PRA.under P same) (.conjLeft (.conjLeft (.conjRight data))))
  have col := Proof.impElim (Proof.impElim opt left) right
  exact membership same (.conjLeft (.conjRight (.conjRight (.conjRight col))))

def exclude (same : Proof Δ (compatible (sourceF r) (targetAt x)))
    (route : Proof Δ (Safe.routes N s labels t r)) : Proof Δ .falsum := by
  have regular := Proof.impElim (Proof.impElim route
    (.impIntro (noMinimum _ (PRA.under _ same) (.logical (.premise .zero)))))
    (.impIntro (noSet (PRA.under _ same) (.logical (.premise .zero))))
  exact membership same ((Proof.conjLeft regular).eqTrans Seal.Regular.questionEq)

end Shapes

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
