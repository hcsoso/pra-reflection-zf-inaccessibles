import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphResolve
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
namespace GraphLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)
namespace Direct
open Separate.Leaf (transKeys edgeKeys)

inductive Rule where
  | trans
  | edge

namespace Rule

def test : Rule → Program 3
  | .trans => Separate.Leaf.rule 10 transKeys
  | .edge => Separate.Leaf.rule 11 edgeKeys

def enabled (op : Rule) (x ctx : Term n) := TreeScan.enabled op.test Replace.scanner x ctx
def siteKey (op : Rule) := Inputs.Test.code (op.enabled (.var 0) (.var 1) (n := 2))

def detect (op : Rule) (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) op.siteKey (op.enabled x g) := by
  have free : QuantifierFree (op.enabled (.var 0) (.var 1) (n := 2)) := .conj (.eq _ _) (.eq _ _)
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have eq : (op.enabled (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      op.enabled x g := by
    simp only [enabled,TreeScan.enabled,TreeScan.ctx,TreeScan.branchValue,lhs,rhs,
      TreeScan.fields,hd,tl,Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_one]
    rfl
  rw [eq] at ok
  exact ok

def target (x : Term n) : Rule → Term n
  | .trans => snd (snd (TreeScan.argument x))
  | .edge => snd (TreeScan.argument x)

def offered (op : Rule) (x : Term n) := joinCode 2 (fst (TreeScan.argument x)) (target x op)
def dest (op : Rule) (x w : Term n) := Depth.atom w (offered op x) Cert.Vault.pathArg

def edgeData (en : Proof Δ (enabled .edge x ctx)) :
    let d := TreeScan.argument x
    Proof Δ (.conj (mem ctx (joinCode 1 (fst d) (snd d))) (mem ctx (Exit.neg (offered .edge x)))) := by
  let d := TreeScan.argument x
  let ys : Fin 1 → Term n := Fin.cases d Fin.elim0
  have left : Proof Δ (.eq (.app .leftCode ys) (fst d)) := .refl _
  have right : Proof Δ (.eq (.app .rightCode ys) (snd d)) := .refl _
  have info := Separate.Leaf.elim (j := 11) (keys := edgeKeys) en
  have keys := Proof.conjRight info
  have src := Separate.Leaf.tag 1 left right
  have dst := fixedEq 8 (Separate.Leaf.tag 2 left right)
  exact .conjIntro
    (Links.memberBridge ((mapTwo .contextMember (.refl ctx) src.symmEq).eqTrans (.conjLeft keys)))
    (Links.memberBridge ((mapTwo .contextMember (.refl ctx) dst.symmEq).eqTrans
      (.conjLeft (.conjRight keys))))

variable {op : Rule}

def denies (hit : Proof Δ (op.enabled x ctx)) : Proof Δ (mem ctx (Exit.neg (op.offered x))) := by
  cases op with
  | edge => exact .conjRight (edgeData hit)
  | trans => exact .conjRight (.conjRight (.conjRight (Cert.Vault.transFacts hit)))

def supply (hit : Proof Δ (op.enabled x ctx))
    (board : Proof Δ (Floyd.physical (snapshot k p b)))
    (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels)) :
    Proof Δ (Synthesis.ready k N table p b log bound w (TreeScan.push (op.offered x) ctx)
      (TreeScan.push Cert.Vault.pathArg xs) (TreeScan.push (op.dest x w) cs) labels) := by
  cases op with
  | edge => exact extendOrder state (member state (.conjLeft (edgeData hit)))
  | trans =>
    have both := Proof.conjRight (Cert.Vault.transFacts hit)
    exact extendOrder state (Floyd.orderTrans (.conjLeft board) (order state (.conjLeft both))
      (order state (.conjLeft (.conjRight both))))

def draw (hit : Proof Δ (op.enabled x ctx))
    (old : Proof Δ (Replay.active k init (issuing k (tickets (extra (graph rest)))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs)) :
    Proof Δ (Forward.result k init (extra (graph rest)) fallback scanner a i table log labels shelf pc x w ctx xs cs) := by
  cases op with
  | trans => exact GraphLeaf.play (d := 10) (by decide) old (.conjLeft (Cert.Vault.transFacts hit))
  | edge => exact GraphLeaf.play (d := 11) (by decide) old (.conjLeft (Cert.Vault.edgeFacts hit))

end Rule

end Direct
end GraphLeaf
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
