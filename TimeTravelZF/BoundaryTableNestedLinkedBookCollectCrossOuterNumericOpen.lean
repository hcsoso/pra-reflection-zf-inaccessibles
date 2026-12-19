import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericGuards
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
def pick (ctx items d : Term n) := Inputs.pick ctx items (tagTerm 11 d)
def env (w ctx xs d : Term n) := Env.extended true w (lhs (pick ctx xs d))
def context (Γ : Aux.Ctx) (d : Term n) :=
  TreeScan.push d (val (Library.Encode.env (Γ.map Aux.F.liftN)))
def values (ctx xs d : Term n) := TreeScan.push (rhs (pick ctx xs d)) xs
def trees (Γ : Aux.Ctx) (w ctx xs cs d : Term n) :=
  TreeScan.push (lhs (pick ctx cs d)) (shifted (env w ctx xs d) xs cs Γ)

def childEntry
    (old : Proof Δ (Parametric.Checked.checks ρ N p s log w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (Parametric.Checked.usable ρ N p s log (env w ctx xs d)
      d (rhs (pick ctx xs d)) (lhs (pick ctx cs d))) := by
  have e := Parametric.Checked.take (Proof.conjRight (Proof.conjRight (Inputs.select old hit)))
  exact attach (Path.Retain.PhysicalReturn.extendSame true _ (.conjRight e))
    (.conjRight (Parametric.number (.conjLeft e)))

def openShelf (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (Shelf.valid k N table p b log bound (env w ctx xs d)
      (context Γ d) (values ctx xs d) (trees Γ w ctx xs cs d)) :=
  Shelf.add (liftShelf _ Γ (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) old))
    (childEntry old hit)

def openPacket (G : Path.Retain.TagReturn.Guard)
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (Parametric.Checked.checks G.op N p s log w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (Parametric.Checked.checks G.op N p s log (env w ctx xs d)
      (context Γ d) (values ctx xs d) (trees Γ w ctx xs cs d)) :=
  Inputs.extend (liftPacket G _ Γ (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) old))
    (Parametric.Checked.give (childEntry old hit))

def openChecked (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (ok : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (Vault.checked k labels tape (snapshot k p b) (env w ctx xs d)
      (context Γ d) (values ctx xs d) (trees Γ w ctx xs cs d)) := by
  have tree := Proof.conjLeft (Shelf.select old hit)
  have data := MobilePair.Tree.read tree (Vault.select (.conjLeft ok) hit)
  refine Proof.conjIntro (Vault.add ?_ (.impElim (.conjRight (.conjRight (.conjRight data))) (headEq _ _)))
    (.conjIntro (openPacket Left.ReserveCheck.packetGuard same (.conjLeft (.conjRight ok)) hit)
      (openPacket (Check.packetGuard k) same (.conjRight (.conjRight ok)) hit))
  refine mapRows _ Γ ?_ (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) old)
    (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (Proof.conjLeft ok))
  intro A x c h link
  have prior := Parametric.Checked.take h
  have row := (Vault.testEq _ _ _ _ _ _ _).symmEq.eqTrans link
  exact (Vault.testEq _ _ _ _ _ _ _).eqTrans ((shift w _ A).mobile prior row)

def openTail (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (ok : Proof Δ (Tail.checks labels (snapshot k p b) ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (Tail.checks labels (snapshot k p b) (context Γ d)
      (values ctx xs d) (trees Γ w ctx xs cs d)) := by
  have tree := Proof.conjLeft (Shelf.select old hit)
  have ph := Head.read tree (Ledger.Physical.select (Proof.conjLeft ok) hit)
  have tr := Unary.readTree tree (TreeCheck.select (Proof.conjRight ok) hit)
  have exactRows := Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) old
  exact .conjIntro (Ledger.Physical.add (physicalRows _ Γ exactRows
    (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (.conjLeft ok)))
    (.impElim (.conjRight (.conjRight (.conjRight ph))) (headEq _ _)))
    (TreeCheck.add (slotsRows _ Γ exactRows
      (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (.conjRight ok)))
      (.impElim (.conjRight (.conjRight (.conjRight tr))) (headEq _ _)))

def openDeep (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (ok : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 11 d))) :
    Proof Δ (ArithmeticReturn.checks log shelf (context Γ d)
      (values ctx xs d) (trees Γ w ctx xs cs d)) := by
  have tree := Proof.conjLeft (Shelf.select old hit)
  have data := Nested.Right.ArithmeticCopy.read tree (Deep.select (.conjRight ok) hit)
  exact .conjIntro (.conjLeft ok) (Deep.add (deepRows _ Γ
    (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) old)
    (Cert.Vault.Rows.rewrite same.symmEq (.refl _) (.refl _) (.conjRight ok)))
    (.impElim (.conjRight (.conjRight (.conjRight data))) (headEq _ _)))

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
