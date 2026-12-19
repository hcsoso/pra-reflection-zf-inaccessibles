import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSupplyProtect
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
namespace SupplyRow
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



def command (x w : Term n) :=
  let y := Facts.pt w (fst (TreeScan.argument x))
  Batch.Mixed.numeralRow (BankTrace.Span.below (BankTrace.Span.below y)) (Paste.rowLevel w (snd (TreeScan.argument x)))

def layout : Term 11 := command (.var 4) (.var 5)

def issueCode : Program 3 :=
  (Response.compile layout).apply₃ (Program.pairCode.apply₂ (.proj 0) (.proj 0)) (.proj 1) (.proj 2)

theorem commandSubst (g v reg pc x w ctx xs cs log shelf : Term n) :
    layout.subst (Response.inputs g v reg pc x w ctx xs cs log shelf) = command x w := by
  simp only [layout,command,Batch.Mixed.numeralRow,Batch.Mixed.delegate,Batch.request,BankTrace.Span.below,
    Facts.pt,Env.get,Env.obj,Paste.rowLevel,Facts.level,Library.Partial.Walk.code,Env.nums,
    TreeScan.argument,TreeScan.instr,TreeScan.fields,joinCode,tagTerm,pair,fst,snd,hd,tl,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst,Response.inputs]
  all_goals rfl

def commandEq (i v g pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary issueCode i (pair v q) g) (command x w)) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let σ := Generate.triple i (pair v q) g
  have e := Response.read (Δ := Δ) layout i v g i pc x w ctx xs cs log shelf
  rw [commandSubst] at e
  exact (ternaryComp (Response.compile layout) _ _ _ σ
    (binaryComp .pairCode (.proj 0) (.proj 0) σ (.equation (.proj 0 σ)) (.equation (.proj 0 σ)))
    (.equation (.proj 1 σ)) (.equation (.proj 2 σ))).eqTrans e

def plan (rest : Program 3) := Forward.choose 23 issueCode rest
def chain (k : Nat) (rest : Program 3) := FreshBank.chain k (plan rest)

def issue (k : Nat) (rest : Program 3) (i v g pc w xs cs log shelf : Term n)
    (h : Proof Δ (.eq x (Stock.cellTerm .zero (tagTerm 23 (pair d e)) ctx .zero .zero))) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    let y := Facts.pt w d
    Proof Δ (.eq (.ternary (tickets (chain k rest)) i (pair v q) g)
      (Batch.Mixed.numeralRow (BankTrace.Span.below (BankTrace.Span.below y)) (Paste.rowLevel w e))) := by
  have op := Forward.opcode h
  refine (Common.skipTags (Common.plan k (FreshBank.plan k (plan rest))) i v g pc w xs cs log shelf
    op Common.passedTags (by decide)).eqTrans ?_
  refine (Forward.skip (d₁ := 17) (by decide) (Common.high k) (FreshBank.plan k (plan rest))
    i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.skip (d₁ := 21) (by decide) (Common.high k) (plan rest)
    i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.accept issueCode rest i v g pc w xs cs log shelf op).eqTrans ?_
  refine (commandEq _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  have arg := Forward.arg h
  have pos := mapTwo getDefault (Proof.refl (Env.obj w)) (leftField arg)
  have form := mapTwo .nodeCode (Proof.refl (.numeral 5)) (mapTwo .pairCode (rightField arg) (Proof.refl .zero))
  have level := Ledger.tailEqOf (Ledger.tailEqOf
    (mapTwo (Library.Partial.Walk.run true) form (Proof.refl (Env.nums w))))
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapOne .pred (mapOne .pred pos)) level))

end SupplyRow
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
