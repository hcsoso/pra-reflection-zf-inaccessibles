import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterQuoteRename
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

variable {A₀ : Aux.F} {t₀ : Aux.Tree}

def witness (at₀ : At k Δ u ⟨.witness A₀ t₀,o,m,Γ⟩) :
    Proof Δ (ruleAt witnessRule (rules k.pred) u) := by
  have ok : (Tree.witness A₀ t₀).check o m Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have shape := Encode.one 6 ea at₀.same (Encode.ident (addr t₀ (A₀ :: Γ.map Aux.F.lift)))
  have tail := (shift (Δ := Δ) Γ).symmEq.eqTrans (mapOne (imageP Commute.targetLift) at₀.same)
  let ys : Fin 2 → Term n := Fin.cases (val (form A₀)) (Fin.cases (Read.context u) Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) ys) (val (form A₀))) := .equation (.proj 0 ys)
  have t : Proof Δ (.eq (.app (.proj 1) ys) (Read.context u)) := .equation (.proj 1 ys)
  exact unary (at₀.eq.eqTrans shape) (TreeScan.fixedEq 10 h)
    (binaryComp .nodeCode _ _ ys h (unaryComp (imageP Commute.targetLift) _ ys t))
    (Encode.presentAt at₀.same ok.1 (Encode.tag 10 ea))
    (TreeScan.transport (.refl _) (Encode.cons ea tail).symmEq (at₀.child (.obj .here)))

def openInstance {arg₀ : Term n}
    (eq : Proof Δ (.eq x (unaryCell 7 arg₀ ctx l)))
    (ef : Proof Δ (.eq (.binary Inst.principal arg₀ ctx) f))
    (ec : Proof Δ (.eq (.binary Inst.child arg₀ ctx) (deniedCtx b ctx)))
    (mem : Proof Δ (present ctx f)) (pos : Proof Δ (present ctx b))
    (ok : Proof Δ (TreeScan.provesAt scanner l (deniedCtx b ctx))) :
    Proof Δ (TreeScan.enabled Inst.rule scanner x ctx) := by
  let y := Term.unary (TreeScan.scan scanner) l
  let z := Term.unary (TreeScan.scan scanner) (.zero (n := n))
  let cell := unaryCell 7 arg₀ ctx l
  have eg : Proof Δ (.eq (TreeScan.ctx cell) ctx) := cellContext _ _ _ _ _
  have el : Proof Δ (.eq (lhs cell) l) := cellLeft _ _ _ _ _
  have hit := memTransport (.refl ctx) (Inst.suppliedEq (Proof.conjLeft (TreeScan.recover ok))) pos
  exact onCell eq (gateIntro (Inst.supplyEq (y := y) (z := z) eg el) (oneEq _) hit
    ((unaryTest 7 Inst.principal Inst.child cell arg₀ ctx l y z f (deniedCtx b ctx)
      (cellArgument _ _ _ _ _ _) eg el ef ec).intro (.conjIntro (.refl _)
        (.conjIntro mem (TreeScan.recover ok)))))

def instanceAt {idx : Nat} (at₀ : At k Δ u ⟨.instanceAt A₀ idx t₀,o,m,Γ⟩) :
    Proof Δ (ruleAt Inst.rule (rules k.pred) u) := by
  obtain ⟨⟨pos,rfl⟩,checked⟩ := at₀.valid
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have eb := (instantiate (Δ := Δ) A₀ idx).symmEq
  have yes := Encode.presentAt at₀.same pos eb
  have no := Encode.presentAt at₀.same checked.1.2 (Encode.tag 8 (Encode.tag 10 ea))
  have shape := Encode.one 7 (Encode.join ea (numeralEquation Encode.args idx)) at₀.same
    (Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same))
  have path : Includes clashRule Replace.scanner := logicalClash _
  exact openInstance (at₀.eq.eqTrans shape) (Inst.principalEq _ _ _) (Inst.childEq _ _ _) no yes
    (Theory.Compile.TowerReplay.fromLibrary k.pred (Library.promote (TreeScan.clash path
      (presentTail _ yes) (presentHead _ _))))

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
