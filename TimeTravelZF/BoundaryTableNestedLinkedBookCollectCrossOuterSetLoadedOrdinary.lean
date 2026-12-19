import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedHigher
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

namespace Higher
open Support.Check.Origin (rightHole)
open Travel.Agreement.Occurrence
open TreeScan.ClosedUse (form)

def pattern : Term n :=
  tagTerm 10 (joinCode 9 (joinCode 2 .zero (.numeral 2))
    (joinCode 9 (tagTerm 3 .zero) (joinCode 2 .one .zero)))

def tag (m₀ : Nat) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (tagTerm m₀ x) (tagTerm m₀ y)) := mapTwo .nodeCode (.refl _) h

def join {A₀ B₀ : Aux.F} (h : Proof Δ (.eq (form A₀) x)) (e : Proof Δ (.eq (form B₀) y)) :
    Proof Δ (.eq (form (.conj A₀ B₀)) (joinCode 9 x y)) :=
  (joinEq A₀ B₀).eqTrans (tag 9 (mapTwo .pairCode h e))

def equation : Proof Δ (.eq goalAt pattern) :=
  (existsEq _).eqTrans (tag 10 (join (GraphLeaf.Step.encoded 0 2)
    (join (GraphLeaf.Step.encodedRoof 0) (GraphLeaf.Step.encoded 1 0))))

def rewriteSource (eq : Proof Δ (.eq f a)) (same : Proof Δ (compatible f goalAt)) :
    Proof Δ (compatible a pattern) :=
  Links.join (Links.formulaEq eq.symmEq) (Links.join same (Links.formulaEq equation))

def membership (same : Proof Δ (compatible f goalAt))
    (eq : Proof Δ (.eq f (tagTerm 10 (joinCode 9 (joinCode 1 i j) h)))) :
    Proof Δ .falsum :=
  Shapes.mismatch (i := 1) (j := 2) (by decide)
    (.conjLeft (Cert.ordered (Signature.unbind (rewriteSource eq same))))

def second (same : Proof Δ (compatible f goalAt))
    (eq : Proof Δ (.eq f (rightHole c))) : Proof Δ .falsum := by
  have outer := Cert.ordered (Signature.unbind (rewriteSource eq same))
  have inner := Cert.ordered (Proof.conjRight outer)
  exact Shapes.mismatch (i := 8) (j := 2) (by decide) (Proof.conjRight inner)

def noMinimum (L : List Aux.F) (same : Proof Δ (compatible (sourceF r) goalAt))
    (hit : Proof Δ (Transfer.Dest.minimum t r L)) : Proof Δ .falsum := by
  match L with
  | [] => exact hit
  | A :: tail =>
    have no : Proof Δ (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)).neg :=
      .impIntro (Shapes.mismatch (i := 11) (j := 10) (by decide)
        (rewriteSource (.conjLeft (.logical (.premise .zero))) (PRA.under _ same)))
    exact noMinimum tail same (.impElim hit no)

def noSet (same : Proof Δ (compatible (sourceF r) goalAt))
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

def exclude (same : Proof Δ (compatible (sourceF r) goalAt))
    (route : Proof Δ (Safe.routes N s labels t r)) : Proof Δ .falsum := by
  have regular := Proof.impElim (Proof.impElim route
    (.impIntro (noMinimum _ (PRA.under _ same) (.logical (.premise .zero)))))
    (.impIntro (noSet (PRA.under _ same) (.logical (.premise .zero))))
  exact membership same ((Proof.conjLeft regular).eqTrans Seal.Regular.questionEq)


def impossible (d₀ : Request) (same : Proof Δ (compatible f goalAt))
    (id₀ : Proof Δ (.eq f (form d₀.body))) : Proof Δ .falsum :=
  Shapes.mismatch (i := 8) (j := 9) (by decide)
    (.conjRight (Cert.ordered (Signature.unbind (rewriteSource (id₀.eqTrans (spelling d₀)) same))))


def graphShape :
    Proof Δ (.eq (form graphFormula) (tagTerm 10 (Exit.neg (form (Aux.Boundary.rawQ 1 2 0))))) := by
  let Q := Aux.Boundary.rawQ 1 2 0
  have e : Proof Δ (.eq (form (.neg Q)) (Exit.neg (form Q))) :=
    fixedEq (xs := Fin.cases .zero (Fin.cases .zero Fin.elim0)) (p := Source.Quote.form Q) 8 (.refl _)
  exact (existsEq _).eqTrans (tag 10 e)

def excludeLater (same : Proof Δ (compatible (sourceF r) goalAt)) (h : Proof Δ (later t r)) :
    Proof Δ .falsum := by
  have no : Proof Δ (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)).neg := by
    apply Proof.impIntro
    have shape := (Proof.conjRight (show Proof (tagFor 8 graphFormula (sourceF r) (Annotation.frame t) :: Δ)
      (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)) from .logical (.premise .zero))).eqTrans graphShape
    exact Shapes.mismatch (i := 8) (j := 9) (by decide)
      (Signature.unbind (rewriteSource shape (PRA.under _ same)))
  have last := Proof.impElim (Proof.conjLeft h) no
  exact membership same ((Proof.conjRight last).eqTrans
    ((existsEq _).eqTrans (tag 10 (join (GraphLeaf.Step.encodedMem 0 3) (.refl _)))))

def ordinary (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (security k N p b labels log))
    (deny : Proof Δ (mem ctx (Exit.neg goalAt))) :
    Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs goalAt)))) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext old deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  apply Proof.impIntro
  have shape := PRA.under (Formula.eq (Annotation.left (note (selectedKey ctx cs goalAt))) .zero) same
  have route := choose (PRA.under _ safe) (PRA.under _ hit) assumeEq
  have no : Proof _ (boundary k (note (selectedKey ctx cs goalAt)) (refAt (fst (selectedKey ctx cs goalAt)))).neg :=
    .impIntro (rejects _ (PRA.under _ shape) (.logical (.premise .zero)) (fun q => impossible q))
  have neither : Proof _ (specialRow k (note (selectedKey ctx cs goalAt)) (refAt (fst (selectedKey ctx cs goalAt)))).neg :=
    .impIntro (excludeLater (PRA.under _ shape) (.impElim (.logical (.premise .zero)) (PRA.under _ no)))
  exact exclude shape (legacy (PRA.under _ (.conjRight safe)) (PRA.under _ hit) assumeEq route neither)

end Higher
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
