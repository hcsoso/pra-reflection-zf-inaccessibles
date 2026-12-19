import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterScan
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
namespace Scan
open Theory.Compile.TowerReplay (rules)

def liftUnary {tag : Nat} {principal child : Program 2} (k : Nat)
    (h : Proof Δ (TreeScan.enabled (unaryRule tag principal child) Replace.scanner x ctx)) :
    Proof Δ (TreeScan.enabled (unaryRule tag principal child) (rules k) x ctx) := by
  have info := unaryElim (j := tag) (principal := principal) (child := child) h (.refl _) (.refl _)
  have ok := Thin.Books.admit k (Proof.conjRight (Proof.conjRight info))
  exact .conjIntro (.conjLeft h) ((unaryTest tag principal child x _ ctx _ _ _ _ _
    (.refl _) (.conjLeft h) (.refl _) (.refl _) (.refl _)).intro
    (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjRight info)) (TreeScan.recover ok))))

def liftInst (k : Nat) (h : Proof Δ (TreeScan.enabled Inst.rule Replace.scanner x ctx)) :
    Proof Δ (TreeScan.enabled Inst.rule (rules k) x ctx) := by
  have parts := Inst.openRule h
  have step := liftUnary k (Proof.conjRight parts)
  let ys := TreeScan.input x (.unary (TreeScan.scan (rules k)) (lhs x)) (.unary (TreeScan.scan (rules k)) (rhs x))
  exact .conjIntro (.conjLeft h) (gateIntro (xs := ys)
    (Inst.supplyEq (x := x) (.conjLeft h) (.refl _)) (oneEq ys) (.conjLeft parts) (.conjRight step))

def liftSplit (scanner : Program 3) (h : Proof Δ (TreeScan.enabled splitRule decide x ctx)) :
    Proof Δ (TreeScan.enabled splitRule scanner x ctx) :=
  .conjIntro (.conjLeft h) ((splitTest x _ _ ctx _ _ (.refl _) (.refl _) (.conjLeft h)).intro (terminalElim h))

def liftClash (scanner : Program 3) (h : Proof Δ (TreeScan.enabled clashRule decide x ctx)) :
    Proof Δ (TreeScan.enabled clashRule scanner x ctx) :=
  .conjIntro (.conjLeft h) ((clashTest x _ ctx _ _ (.refl _) (.conjLeft h)).intro (clashElim h))

inductive Terminal : {q : Program 3} → Replace.Branch q → Prop where
  | freshLeaf : Terminal .freshLeaf
  | trans : Terminal .trans
  | edge : Terminal .edge
  | roof : Terminal .roof
  | insert : Terminal .insert
  | collection : Terminal .collection

def reject {p r : Formula n} (no : Proof Δ p.neg)
    (pos : ∀ {Γ : List (Formula n)}, Proof Γ r → Proof Γ p) {R : Formula n} :
    Proof Δ (.imp r R) :=
  .impIntro (.absurd (.impElim (PRA.under _ no) (pos (.logical (.premise .zero)))))

def legacy {R : Formula n}
    (off : Proof Δ (exhausted (rules k) u))
    (tree : Proof Δ (TreeScan.provesAt Replace.scanner (Read.subject u) (Read.context u)))
    (arith : Links.ArithmeticCases Δ (Read.subject u) (Read.context u) R)
    (leaves : ∀ {q : Program 3} (br : Replace.Branch q), Terminal br →
      Proof Δ (.imp (ruleAt q Replace.scanner u) R)) :
    Proof Δ R := by
  have a₁ := Proof.conjRight off
  have a₂ := Proof.conjRight a₁
  have a₃ := Proof.conjRight a₂
  have a₄ := Proof.conjRight a₃
  have a₅ := Proof.conjRight a₄
  refine Replace.casesAt tree arith (Read.remaining (.conjLeft off) ?_)
  intro q br hit
  match br with
  | .cut => exact reject (.conjLeft a₁) (Thin.Books.promoteCut k)
  | .clash => exact reject (.conjLeft a₂) (liftClash _)
  | .unpack => exact reject (.conjLeft a₃) (liftUnary k)
  | .witness => exact reject (.conjLeft a₄) (liftUnary k)
  | .split => exact reject (.conjLeft a₅) (liftSplit _)
  | .inst => exact reject (.conjRight a₅) (liftInst k)
  | .diagonal | .symmetry | .congrEq | .congrMem | .raw | .join | .axiomLeaf ..
  | .keep .. | .single | .freshKeep | .inserted => exact False.elim hit
  | .freshLeaf => exact leaves .freshLeaf .freshLeaf
  | .trans => exact leaves .trans .trans
  | .edge => exact leaves .edge .edge
  | .roof => exact leaves .roof .roof
  | .insert => exact leaves .insert .insert
  | .collection => exact leaves .collection .collection
end Scan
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
