import TimeTravelZF.BoundaryTableNestedLinkedBookOrdinary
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

def matrixAt (x : Term n) := snd (argument x)
def target (x : Term n) := Term.unary TriggerKeys.collectKey (pair (firstArg x) (matrixAt x))
def ticket (x ctx cs : Term n) := selectedKey ctx cs (target x)

def facts (w ctx x : Term n) :=
  Formula.conj (Internal.lower (size (Env.obj w)) (.unary .succ (firstArg x)))
    (.conj (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) (matrixAt x))
      (mem ctx (Exit.neg (target x))))

def scan (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx))
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) :
    Proof Δ (facts w ctx x) := by
  let z := argument x
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have arg := (PairRange.allPairs (Δ := Δ) z).symmEq
  have info := Leaf.elim (j := 19) (keys := [Lowering.fixed 8 TriggerKeys.collectKey]) en
  have key : Proof Δ (.eq (.app TriggerKeys.collectKey ys) (target x)) := mapOne TriggerKeys.collectKey arg
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 key).symmEq (.conjLeft (.conjRight info)))
  have shape := (Proof.conjLeft info).eqTrans (Seal.Back.Ordinary.leafChange arg)
  have sc := WidthScan.collectPart (WidthScan.change shape (.refl _) width)
  exact .conjIntro (.conjLeft sc) (.conjIntro (.conjRight sc) hit)

open Shapes (mismatch)

def rewriteSource (eq : Proof Δ (.eq f a)) (same : Proof Δ (compatible f (target x))) :
    Proof Δ (compatible a (tagTerm 10 (Exit.neg (Support.Check.Origin.colHole (firstArg x) (matrixAt x))))) :=
  Links.join (Links.formulaEq eq.symmEq)
    (Links.join same (Links.formulaEq (Support.Check.Origin.collectionKey _ _)))

def conjunction (same : Proof Δ (compatible f (target x)))
    (eq : Proof Δ (.eq f (tagTerm 10 (joinCode 9 i j)))) :
    Proof Δ .falsum :=
  mismatch (i := 9) (j := 8) (by decide) (Signature.unbind (rewriteSource eq same))

def noMinimum (L : List Aux.F) (same : Proof Δ (compatible (sourceF r) (target x)))
    (hit : Proof Δ (Transfer.Dest.minimum t r L)) : Proof Δ .falsum := by
  match L with
  | [] => exact hit
  | A :: tail =>
    have no : Proof Δ (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)).neg :=
      .impIntro (mismatch (i := 11) (j := 10) (by decide)
        (rewriteSource (.conjLeft (.logical (.premise .zero))) (PRA.under _ same)))
    exact noMinimum tail same (.impElim hit no)

def noSet (same : Proof Δ (compatible (sourceF r) (target x)))
    (opt : Proof Δ (Safe.options N s labels t r)) : Proof Δ .falsum := by
  have left : Proof Δ (Safe.insertion false N s labels t r).neg := by
    let P := Safe.insertion false N s labels t r
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have data := Proof.conjRight (Proof.conjRight h)
    exact .impIntro (conjunction (PRA.under P same) (.conjLeft (.conjLeft (.conjRight data))))
  have right : Proof Δ (Safe.insertion true N s labels t r).neg := by
    let P := Safe.insertion true N s labels t r
    have h : Proof (P :: Δ) P := .logical (.premise .zero)
    have data := Proof.conjRight (Proof.conjRight h)
    exact .impIntro (conjunction (PRA.under P same) (.conjLeft (.conjLeft (.conjRight data))))
  have col := Proof.impElim (Proof.impElim opt left) right
  exact conjunction same (.conjLeft (.conjRight (.conjRight (.conjRight col))))

def exclude (same : Proof Δ (compatible (sourceF r) (target x)))
    (route : Proof Δ (Safe.routes N s labels t r)) : Proof Δ .falsum := by
  have regular := Proof.impElim (Proof.impElim route
    (.impIntro (noMinimum _ (PRA.under _ same) (.logical (.premise .zero)))))
    (.impIntro (noSet (PRA.under _ same) (.logical (.premise .zero))))
  exact conjunction same ((Proof.conjLeft regular).eqTrans Seal.Regular.questionEq)

def ordinaryKey (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (Safe.valid k N p b labels log))
    (deny : Proof Δ (mem ctx (Exit.neg (target x)))) :
    Proof Δ (nonzeroTerm (Annotation.left (note (ticket x ctx cs)))) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext old deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  apply Proof.impIntro
  have cls := Transfer.Dest.classify (PRA.under _ (Proof.conjLeft safe))
    (PRA.under _ (Proof.conjRight safe)) (PRA.under _ hit) assumeEq
  exact exclude (PRA.under _ same) (Safe.routeProof assumeEq cls)

def nonzero {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (nonzeroTerm (Annotation.left (note (ticket x ctx cs)))) := by
  have ready := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft ready)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have width := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight site))))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have keys := scan en width
  exact ordinaryKey rows safe (.conjRight (.conjRight keys))

def law (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
    (.conj (facts w ctx x) (nonzeroTerm (Annotation.left (note (ticket x ctx cs))))))

def checked (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (law k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  have en : Proof (E :: P :: Δ) E := .logical (.premise .zero)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft h))
  have width := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight site))))
  exact .impIntro (.impIntro (.conjIntro (scan en width) (nonzero h en)))

def checkInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact checked _ _ _ _ _ _ _ _ _ _ _ _ _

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
