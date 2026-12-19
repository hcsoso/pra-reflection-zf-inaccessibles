import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedLocal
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
set_option maxHeartbeats 520000
set_option pp.maxSteps 190

def readSlot : Program 3 := Test.term (index (note (selectedKey (.var 0) (.var 1) (.var 2))))

def readSlotEq (ctx cs f : Term n) :
    Proof Δ (.eq (.ternary readSlot ctx cs f) (index (note (selectedKey ctx cs f)))) := by
  let σ := Generate.triple ctx cs f
  have e := Test.termEq (Δ := Δ) σ (index (note (selectedKey (.var 0) (.var 1) (.var 2))))
  simp only [index,Env.obj,selectedKey,note,noteAt,Cert.pointer,Cert.details,
    Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,Annotation.frame,hd,Term.numeral,Term.subst_zero,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst] at e
  exact e

def slotCode : Program 1 :=
  let L := fun p : Program 1 => Program.leftCode.apply₁ p
  let R := fun p : Program 1 => Program.rightCode.apply₁ p
  let body := R (L (R (R (.proj 0))))
  let args := L (R body)
  readSlot.apply₃ (L args) (R args) (L body)

def slotEq (v ctx cs f log shelf origin : Term n) :
    Proof Δ (.eq (.unary slotCode (Service.request v ctx cs f log shelf origin)) (index (note (selectedKey ctx cs f)))) := by
  let q := Service.request v ctx cs f log shelf origin
  let σ : Fin 1 → Term n := Fin.cases q Fin.elim0
  have id : Proof Δ (.eq (.app (.proj 0) σ) q) := .equation (.proj 0 σ)
  have code := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have key := (unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _)
  have kids := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have args := (unaryComp .leftCode _ σ kids).eqTrans (pairFields.left _ _)
  have left := (unaryComp .leftCode _ σ args).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ σ args).eqTrans (pairFields.right _ _)
  exact (ternaryComp readSlot _ _ _ σ left right key).eqTrans (readSlotEq _ _ _)


def ticket (k : Nat) : Program 3 :=
  Batch.Mixed.wrap ((Command.drawCode k).apply₂ regPart
    (Program.nodeCode.apply₂ (.zero 3) (slotCode.apply₁ queuePart)))

def ticketEq (k : Nat) (i v g q : Term n) :
    Proof Δ (.eq (.ternary (ticket k) i (pair v q) g)
      (Batch.Mixed.original (Command.issueDraw k (Generate.decode v).board
        (Permanent.roof (.unary slotCode q))))) := by
  let ys := Generate.triple i (pair v q) g
  have eq := (binaryComp (Command.drawCode k) regPart _ ys
    (regEq (Δ := Δ) i g (.refl _))
    (binaryComp .nodeCode (.zero 3) _ ys (.equation (.zero ys))
      (unaryComp slotCode queuePart ys (queueEq i g (.refl _))))).eqTrans
    (Command.drawCodeEq _ _ _)
  exact (Batch.Mixed.wrapEq _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))

def actual (k : Nat) (i v g z ctx cs f log shelf origin : Term n) :
    let q := Service.request z ctx cs f log shelf origin
    Proof Δ (.eq (.ternary (ticket k) i (pair v q) g)
      (Batch.Mixed.original (Command.issueDraw k (Generate.decode v).board
        (Permanent.roof (index (note (selectedKey ctx cs f))))))) := by
  let ξ := Service.request z ctx cs f log shelf origin
  have eq := slotEq (Δ := Δ) z ctx cs f log shelf origin
  have draw := (Command.drawCodeEq (Δ := Δ) k v (Permanent.roof (.unary slotCode ξ))).symmEq
  have change := draw.eqTrans ((mapTwo (Command.drawCode k) (.refl _)
    (mapTwo .nodeCode (.refl .zero) eq)).eqTrans (Command.drawCodeEq _ _ _))
  exact (ticketEq k i v g ξ).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) change))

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
