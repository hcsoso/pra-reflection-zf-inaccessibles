import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericRows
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
open Ledger
variable {B₀ : Aux.F}

def Transfer.physical (h : Transfer Δ w v A₀ σ₀ B₀)
    (old : Proof Δ (Parametric.Checked.usable ρ N p s log w (val (form B₀)) x c))
    (ok : Proof Δ (Ledger.Physical.ok s c)) :
    Proof Δ (Ledger.Physical.ok s (NumericLift.rebuild A₀ v x c)) := by
  have t := h.atOwner (Proof.conjRight old)
  have dst := LeastEdges.numbers (op := ρ) (N := N) (p := p) (s := s)
    (log := log) (x := x) (c := c) A₀ σ₀ Signed.Term.var t.objects
  rw [t.src,Aux.subN_id] at dst
  exact dst (.conjLeft old) ok

def physicalRows (a : Term n) (Γ : Aux.Ctx)
    (old : Proof Δ (Parametric.Checked.checks ρ N p s log w (val (Library.Encode.env Γ)) xs cs))
    (ok : Proof Δ (Ledger.Physical.aligned s (val (Library.Encode.env Γ)) xs cs)) :
    let v := Env.extended true w a
    Proof Δ (Ledger.Physical.aligned s (val (Library.Encode.env (Γ.map Aux.F.liftN)))
      xs (shifted v xs cs Γ)) := by
  refine mapRows _ Γ ?_ old ok
  intro A x c h link
  have prior := Parametric.Checked.take h
  have row := (Ledger.Physical.testEq s _ _ _).symmEq.eqTrans link
  exact (Ledger.Physical.testEq s _ _ _).eqTrans ((shift w a A).physical prior row)

def Transfer.slots (h : Transfer Δ w v A₀ σ₀ B₀)
    (old : Proof Δ (Parametric.Checked.usable ρ N p s log w (val (form B₀)) x c))
    (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild A₀ v x c)) := by
  have t := h.atOwner (Proof.conjRight old)
  have dst := LeastSlots.numbers (labels := labels) (op := ρ) (N := N) (p := p) (s := s)
    (log := log) (x := x) (c := c) A₀ σ₀ Signed.Term.var t.objects
  rw [t.src,Aux.subN_id] at dst
  exact dst t.link (.conjLeft old) ok

def slotsRows (a : Term n) (Γ : Aux.Ctx)
    (old : Proof Δ (Parametric.Checked.checks ρ N p s log w (val (Library.Encode.env Γ)) xs cs))
    (ok : Proof Δ (TreeCheck.aligned labels s (val (Library.Encode.env Γ)) xs cs)) :
    let v := Env.extended true w a
    Proof Δ (TreeCheck.aligned labels s (val (Library.Encode.env (Γ.map Aux.F.liftN)))
      xs (shifted v xs cs Γ)) := by
  refine mapRows _ Γ ?_ old ok
  intro A x c h link
  have prior := Parametric.Checked.take h
  have row := (TreeCheck.testEq labels s _ _ _).symmEq.eqTrans link
  exact (TreeCheck.testEq labels s _ _ _).eqTrans ((shift w a A).slots prior row)

def Transfer.deep (h : Transfer Δ w v A₀ σ₀ B₀)
    (old : Proof Δ (Parametric.Checked.usable ρ N p s log w (val (form B₀)) x c))
    (ok : Proof Δ (Deep.ok  c)) :
    Proof Δ (Deep.ok  (NumericLift.rebuild A₀ v x c)) := by
  have t := h.atOwner (Proof.conjRight old)
  have dst := LeastDeep.numbers (op := ρ) (N := N) (p := p) (s := s)
    (log := log) (x := x) (c := c) (y := owner c) (v := v) (Δ := Δ) A₀ σ₀
  rw [t.src] at dst
  exact dst t.link (.conjLeft old) ok

def deepRows (a : Term n) (Γ : Aux.Ctx)
    (old : Proof Δ (Parametric.Checked.checks ρ N p s log w (val (Library.Encode.env Γ)) xs cs))
    (ok : Proof Δ (Deep.aligned  (val (Library.Encode.env Γ)) xs cs)) :
    let v := Env.extended true w a
    Proof Δ (Deep.aligned  (val (Library.Encode.env (Γ.map Aux.F.liftN)))
      xs (shifted v xs cs Γ)) := by
  refine mapRows _ Γ ?_ old ok
  intro A x c h link
  have prior := Parametric.Checked.take h
  have row := (Deep.testEq  _ _ _).symmEq.eqTrans link
  exact (Deep.testEq  _ _ _).eqTrans ((shift w a A).deep prior row)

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
