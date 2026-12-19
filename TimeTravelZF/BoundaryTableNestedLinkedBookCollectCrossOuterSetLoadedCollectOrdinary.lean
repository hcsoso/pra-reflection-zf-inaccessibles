import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectAppend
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Denied
open Travel.Agreement.Occurrence

def noEx (same : Proof Δ (compatible f (Exit.neg g)))
    (eq : Proof Δ (.eq f (tagTerm 10 h))) : Proof Δ .falsum :=
  Shapes.mismatch (i := 10) (j := 8) (by decide)
    (Links.join (Links.formulaEq eq.symmEq) same)

def noMinimum (L : List Aux.F) (same : Proof Δ (compatible (sourceF r) (Exit.neg g)))
    (hit : Proof Δ (Transfer.Dest.minimum t r L)) : Proof Δ .falsum := by
  match L with
  | [] => exact hit
  | A :: tail =>
    have no : Proof Δ (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)).neg :=
      .impIntro (Shapes.mismatch (i := 11) (j := 8) (by decide)
        (Links.join (Links.formulaEq (Proof.conjLeft (show Proof (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r) :: Δ) (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)) from .logical (.premise .zero))).symmEq) (PRA.under _ same)))
    exact noMinimum tail same (.impElim hit no)

def noSet (same : Proof Δ (compatible (sourceF r) (Exit.neg g)))
    (opt : Proof Δ (Safe.options N s labels t r)) : Proof Δ .falsum := by
  have left : Proof Δ (Safe.insertion false N s labels t r).neg := by
    let P := Safe.insertion false N s labels t r
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have data := Proof.conjRight (Proof.conjRight h)
    exact .impIntro (noEx (PRA.under P same) (.conjLeft (.conjLeft (.conjRight data))))
  have right : Proof Δ (Safe.insertion true N s labels t r).neg := by
    let P := Safe.insertion true N s labels t r
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have data := Proof.conjRight (Proof.conjRight h)
    exact .impIntro (noEx (PRA.under P same) (.conjLeft (.conjLeft (.conjRight data))))
  have col := Proof.impElim (Proof.impElim opt left) right
  exact noEx same (.conjLeft (.conjRight (.conjRight (.conjRight col))))

def exclude (same : Proof Δ (compatible (sourceF r) (Exit.neg g)))
    (route : Proof Δ (Safe.routes N s labels t r)) : Proof Δ .falsum := by
  have regular := Proof.impElim (Proof.impElim route
    (.impIntro (noMinimum _ (PRA.under _ same) (.logical (.premise .zero)))))
    (.impIntro (noSet (PRA.under _ same) (.logical (.premise .zero))))
  exact noEx same ((Proof.conjLeft regular).eqTrans Seal.Regular.questionEq)



def excludeLater (same : Proof Δ (compatible (sourceF r) (Exit.neg g))) (h : Proof Δ (later t r)) :
    Proof Δ .falsum := by
  have no : Proof Δ (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)).neg := by
    apply Proof.impIntro
    have shape := (Proof.conjRight (show Proof (tagFor 8 graphFormula (sourceF r) (Annotation.frame t) :: Δ)
      (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)) from .logical (.premise .zero))).eqTrans Higher.graphShape
    exact noEx (PRA.under _ same) shape
  have last := Proof.impElim (Proof.conjLeft h) no
  exact noEx same ((Proof.conjRight last).eqTrans counterEq)

def ordinary (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (security k N p b labels log))
    (deny : Proof Δ (mem ctx (Exit.neg (Exit.neg g)))) :
    Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (Exit.neg g))))) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext old deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  apply Proof.impIntro
  have shape := PRA.under (Formula.eq (Annotation.left (note (selectedKey ctx cs (Exit.neg g)))) .zero) same
  have route := choose (PRA.under _ safe) (PRA.under _ hit) assumeEq
  have no : Proof _ (boundary k (note (selectedKey ctx cs (Exit.neg g))) (refAt (fst (selectedKey ctx cs (Exit.neg g))))).neg :=
    .impIntro (rejects _ (PRA.under _ shape) (.logical (.premise .zero)) (fun q same eq => noEx same (eq.eqTrans (spelling q))))
  have neither : Proof _ (specialRow k (note (selectedKey ctx cs (Exit.neg g))) (refAt (fst (selectedKey ctx cs (Exit.neg g))))).neg :=
    .impIntro (excludeLater (PRA.under _ shape) (.impElim (.logical (.premise .zero)) (PRA.under _ no)))
  exact exclude shape (legacy (PRA.under _ (.conjRight safe)) (PRA.under _ hit) assumeEq route neither)


end Denied
end Collect

end Permit
end Loaded
end SetBirth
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
