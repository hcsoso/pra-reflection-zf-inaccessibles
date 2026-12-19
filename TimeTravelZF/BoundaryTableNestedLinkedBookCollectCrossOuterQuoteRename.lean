import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterQuoteLogic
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
namespace Quoted
open Theory.Compile.TowerReplay (rules)
open TreeScan.Library
open Aux
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {site : Site} {o m : Nat}

open TreeScan.Witness Lowering
def numberBody (op : Program 2) (a r key : Term n)
    (fit : Proof Δ (Internal.lower r (tagTerm 11 a))) :
    Proof Δ (.eq (Rename.Target.entry op (tagTerm 11 a) r key) (tagTerm 11 (Rename.Target.entry op a r key))) := by
  let xs := Rename.Target.args op (tagTerm 11 a) r key
  have t := Rename.Target.top (Δ := Δ) op 11 a r key
  have out := Rename.Target.read (Rename.Target.payload op 11 a r key) (Rename.Target.allowance op _ r key) (TreeScan.sameLevel fit (bodySmaller _ _))
  refine (courseEquation (Rename.Target.step op) (Rename.key (tagTerm 11 a) r) key).eqTrans ?_
  unfold Rename.Target.step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 8 _ t (skipLt 8 3 _ t
    (skipLt 9 2 _ t (skipLt 10 1 _ t (skipLt 11 0 _ t out)))))

def numberP {xs : Fin 2 → Term n} {op p q : Program 2} {c j : Nat}
    (h : On Δ xs op c j p q) : On Δ xs op c j (Lowering.fixed 11 p) (Lowering.fixed 11 q) := by
  refine Witness.change (fixedEq 11 (Proof.refl _)) (fixedEq 11 (Proof.refl _)) ?_
  intro r key room lev dat
  exact (numberBody op _ r key room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) (h (room.below (bodySmaller _ _)) lev dat))

/-- The numerical binder leaves the object depth unchanged. -/
def rename {op : Program 2} {c j l m : Nat} {σ : Nat → Nat}
    (xs : Fin 2 → Term n) (h : Separate.Change op c j l m σ) (A : Aux.F) :
    On Δ xs op c j (form A) (form (A.rename σ)) := by
  intro r key room lev dat
  match A with
  | .eq i t =>
    refine Witness.change (fixedEq 0 (binaryComp .pairCode _ _ xs (numeralEquation xs i)
      (numeralEquation xs t))) (fixedEq 0 (binaryComp .pairCode _ _ xs
        (numeralEquation xs (σ i)) (numeralEquation xs (σ t)))) ?_ room lev dat
    intro r key _ lev dat
    exact (Rename.Target.atPair op 0 (by decide) _ _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (slotAt (h.index i) lev dat)
        (slotAt (h.index t) lev dat)))
  | .mem i t => exact Witness.raw xs (h.index i) (h.index t) room lev dat
  | .prec i t => exact Separate.prec h xs i t room lev dat
  | .roof i => exact Separate.roof h xs i room lev dat
  | .bank i =>
    refine Witness.change (fixedEq 4 (numeralEquation xs i))
      (fixedEq 4 (numeralEquation xs (σ i))) ?_ room lev dat
    intro r key _ lev dat
    exact (Rename.Target.atBank op _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (slotAt (h.index i) lev dat))
  | .row t i =>
    refine Witness.change (fixedEq 5 (binaryComp .pairCode (num t) _ xs (.refl _) (numeralEquation xs i)))
      (fixedEq 5 (binaryComp .pairCode (num t) _ xs (.refl _) (numeralEquation xs (σ i)))) ?_ room lev dat
    intro r key _ lev dat
    exact (Rename.Target.atRow op _ _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (slotAt (h.index i) lev dat)))
  | .numEq _ _ =>
    refine Witness.change (fixedEq 6 (.refl _)) (fixedEq 6 (.refl _)) ?_ room lev dat
    intro r key _ lev dat
    exact Rename.Target.atNumEq op _ r key
  | .lt _ _ =>
    refine Witness.change (fixedEq 7 (.refl _)) (fixedEq 7 (.refl _)) ?_ room lev dat
    intro r key _ lev dat
    exact Rename.Target.atLt op _ r key
  | .neg A => exact negP (rename xs h A) room lev dat
  | .conj A B => exact Witness.bothP (rename xs h A) (rename xs h B) room lev dat
  | .ex A => exact exP (rename xs h.below A) room lev dat
  | .exN A => exact numberP (rename xs h A) room lev dat
termination_by structural A

def shift (Γ : Aux.Ctx) :
    Proof Δ (.eq (imageOf Commute.targetLift (val (Encode.env Γ)))
      (val (Encode.env (Γ.map Aux.F.lift)))) := by
  match Γ with
  | [] => exact Witness.empty Encode.args
  | A :: tail => exact Witness.cons (rename Encode.args (Separate.lifting 0) A) (shift tail)
termination_by structural Γ

def instantiate (A : Aux.F) (i : Nat) :
    Proof Δ (.eq (Inst.result (val (form A)) (.numeral i)) (val (form (A.inst i)))) :=
  Witness.renamed (rename Encode.args (Separate.opening 0 i) A)

end Quoted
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
