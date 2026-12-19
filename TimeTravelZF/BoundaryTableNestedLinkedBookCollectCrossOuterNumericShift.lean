import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericPlay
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}

/-- A change of numeric environment acts backwards on the source formula.
An entry can carry an owner with different coding but identical projections. -/
structure Transfer (Δ : List (Formula n)) (w v : Term n) (A : Aux.F)
    (σ : Nat → Aux.Num) (B : Aux.F) where
  src : A.substN σ = B
  objects : Proof Δ (.eq (Env.obj w) (Env.obj v))
  link : Proof Δ (agreement w v (val (form B)) (val (form A)))

variable {B₀ : Aux.F}

def Transfer.atOwner (h : Transfer Δ w v A₀ σ₀ B₀) (e : Proof Δ (equalEnv w y)) :
    Transfer Δ y v A₀ σ₀ B₀ where
  src := h.src
  objects := (Proof.conjLeft e).symmEq.eqTrans h.objects
  link := (mapTwo (Library.Partial.Walk.run true) (.refl _) (Proof.conjRight e).symmEq).eqTrans h.link

def Transfer.entry (h : Transfer Δ w v A₀ σ₀ B₀)
    (old : Proof Δ (Shelf.entry k N table p b log bound w (val (form B₀)) x c)) :
    Proof Δ (Shelf.entry k N table p b log bound v (val (form A₀)) x
      (NumericLift.rebuild A₀ v x c)) := by
  have t := h.atOwner (Proof.conjRight old)
  have dst := LeastLift.inverseCorrect (k := k) (N := N) (table := table) (p := p)
    (b := b) (s := snapshot k p b) (log := log) (bound := bound) (x := x) (c := c)
    A₀ σ₀ t.objects
  rw [t.src] at dst
  exact attach (.conjIntro (.refl _) (.refl _)) (dst t.link (.conjLeft old))

def Transfer.mobile (h : Transfer Δ w v A₀ σ₀ B₀)
    (old : Proof Δ (Parametric.Checked.usable ρ N p s log w (val (form B₀)) x c))
    (ok : Proof Δ (MobilePair.Tree.ok k labels tape bound s c)) :
    Proof Δ (MobilePair.Tree.ok k labels tape bound s (NumericLift.rebuild A₀ v x c)) := by
  have t := h.atOwner (Proof.conjRight old)
  have dst := Lower.liftMobile (k := k) (labels := labels) (tape := tape) (bound := bound)
    (ρ := ρ) (N := N) (p := p) (s := s) (log := log) (x := x) (c := c) A₀ σ₀ t.objects
  rw [t.src] at dst
  exact dst (.conjLeft old) ok

def Transfer.guard (G : Path.Retain.TagReturn.Guard) (h : Transfer Δ w v A₀ σ₀ B₀)
    (old : Proof Δ (Parametric.Checked.usable G.op N p s log w (val (form B₀)) x c)) :
    Proof Δ (Parametric.Checked.usable G.op N p s log v (val (form A₀)) x
      (NumericLift.rebuild A₀ v x c)) := by
  have dst := Lower.liftGuard (Δ := Δ) (N := N) (p := p) (s := s) (log := log)
    (y := owner c) (v := v) (x := x) (c := c) G A₀ σ₀
  rw [h.src] at dst
  exact attach (.conjIntro (.refl _) (.refl _)) (dst (.conjLeft old))

def drop : Nat → Aux.Num := ZF.push (Signed.Term.var 0) Signed.Term.var

theorem cancel (A : Aux.F) : A.liftN.substN drop = A := by
  unfold Aux.F.liftN
  rw [Aux.subN_comp]
  exact Aux.subN_id A

def shift (w a : Term n) (A : Aux.F) :
    Transfer Δ w (Env.extended true w a) A.liftN drop A where
  src := cancel A
  objects := (Proof.conjLeft (Env.extendEq true w a)).symmEq
  link := ((Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.numberLift w a A).eqTrans
    (Library.Partial.Walk.codeEq _ _).symmEq)).symmEq

def instanceAt (w : Term n) (A : Aux.F) (t : Aux.Num)
    (key : Proof Δ (.eq a (.binary numberAt w (val (num t))))) :
    Transfer Δ w (Env.extended true w a) A (ZF.push t Signed.Term.var) (A.instN t) where
  src := rfl
  objects := (Proof.conjLeft (Env.extendEq true w a)).symmEq
  link := Library.Partial.Walk.returnBody (A := A) (B := A) t key (.refl _)

end Numeric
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
