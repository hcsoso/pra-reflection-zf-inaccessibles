import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetFunds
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

namespace Mobile


def Clear (k : Nat) (labels tape : Term n) (Δ : List (Formula n)) (ρ : Program 2) (N p s log f : Term n) :=
  ∀ {y g x c : Term n}, Proof Δ (compatible g f) →
    Proof Δ (Parametric.valid ρ N p s log y g x c) → Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s c)

def negative : Clear k labels tape Δ ρ N p s log (Exit.neg f) := by
  intro y g x c same tree
  have eq := Cert.Vault.Dynamic.reveal (j := 7) ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  refine (mapTwo (paramCourse (MobilePair.Tree.step k)) (Proof.conjLeft dst)
    (.refl (pair (pair labels tape) (pair (size tape) s)))).eqTrans ?_
  exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 8) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))

def edge : Clear k labels tape Δ ρ N p s log (joinCode 2 a b) := by
  intro y g x c same tree
  have eq := Cert.Vault.Dynamic.reveal (j := 1) ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have e := (Library.Partial.Walk.start (Δ := Δ) true (tagTerm 2 (tl g)) (Env.nums y)).eqTrans
    (Library.Partial.Walk.atom true 2 (by decide) _ _ _)
  refine (mapTwo (paramCourse (MobilePair.Tree.step k)) (Proof.conjLeft dst)
    (.refl (pair (pair labels tape) (pair (size tape) s)))).eqTrans ?_
  exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 2) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))

def both (left : Clear k labels tape Δ ρ N p s log a) (right : Clear k labels tape Δ ρ N p s log b) :
    Clear k labels tape Δ ρ N p s log (joinCode 9 a b) := by
  intro y g x c same tree
  have eq := Cert.exposePair ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have cmp := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) same)
  have children := Proof.conjRight (Parametric.split dst)
  have l := left (Proof.conjLeft cmp)
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft children))
  have r := right (Proof.conjRight cmp)
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight children))
  refine (mapTwo (paramCourse (MobilePair.Tree.step k)) (Proof.conjLeft dst)
    (.refl (pair (pair labels tape) (pair (size tape) s)))).eqTrans ?_
  exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 9) (j := 1) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
      (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))

def binder (body : Clear k labels tape Δ ρ N p s log a) : Clear k labels tape Δ ρ N p s log (tagTerm 10 a) := by
  intro y g x c same tree
  have eq := Cert.Vault.Dynamic.reveal (j := 9) ((Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _))
  have dst := Parametric.relabel (.refl _) eq (.refl _) tree
  have cmp := Signature.unbind (Links.join (Links.formulaEq eq.symmEq) same)
  have ok := body cmp (.conjRight (.conjRight (Parametric.object dst)))
  refine (mapTwo (paramCourse (MobilePair.Tree.step k)) (Proof.conjLeft dst)
    (.refl (pair (pair labels tape) (pair (size tape) s)))).eqTrans ?_
  exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 10) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ ok)) (ProofTree.inactive (by decide)))))

def insertClear (x : Term n) : Clear k labels tape Δ ρ N p s log (targetAt x) := by
  intro y g z c same tree
  exact binder (both edge (both edge (both negative negative)))
    (Links.join same (Links.formulaEq (Support.Check.Origin.insertKey _ _ _))) tree

def collectClear (x : Term n) : Clear k labels tape Δ ρ N p s log (Collection.target x) := by
  intro y g z c same tree
  exact binder negative (Links.join same (Links.formulaEq (Support.Check.Origin.collectionKey _ _))) tree


end Mobile

open Path.Retain

def finish
    (paid : let g := SourceBudget.input k a
            let r := Batch.Mixed.now k policy g i
            Proof Δ (funds k labels tape (header g).budget r.log table log))
    (past : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
            Proof Δ (.conj (Scan.holds k labels tape r.log log shelf)
              (Vault.checked k labels tape (snapshot k r.log r.board) (ProofTree.Context.resume (note z))
                (savedCtx z) (savedXs z) (savedTrees shelf z))))
    (matched : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
               Proof Δ (Selected.matchAt k w f z r))
    (clear : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
             Mobile.Clear k labels tape Δ Left.ReserveCheck.test .zero .zero
               (snapshot k r.log r.board) .zero f)
    (same : Proof Δ (compatible (source z) f))
    (left : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
            Proof Δ (Left.ReserveCheck.tree (snapshot k r.log r.board)
              (Nested.Right.moved k (Shelf.saved z) w) f (fst (snd (snd q))) (snd (snd (snd q)))))
    (right : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
             Proof Δ (Check.tree k (snapshot k r.log r.board)
               (Nested.Right.moved k (Shelf.saved z) w) f (fst (snd (snd q))) (snd (snd (snd q))))) :
    Proof Δ (Branch.guards k policy a i table log labels tape (ProofTree.Context.resume (note z)) shelf
      (TreeScan.push (source z) (savedCtx z)) (TreeScan.push (fst (snd (snd q))) (savedXs z))
      (TreeScan.push (returnTree k z w f q) (savedTrees shelf z))) := by
  have l := TagReturn.rebuildValid (k := Left.ReserveCheck.packetGuard) (t := .zero) (h := .zero) matched left
  have r := TagReturn.rebuildValid (k := Check.packetGuard k) (t := .zero) (h := .zero) matched right
  have hold := Proof.conjRight paid
  have bank := Proof.conjLeft hold
  have tests := Proof.conjRight hold
  exact .conjIntro (.conjLeft paid) (.conjIntro (.conjLeft bank)
    (.conjIntro (.conjLeft (.conjRight bank)) (.conjIntro (.conjRight (.conjRight bank))
      (.conjIntro (.conjLeft tests) (.conjIntro (.conjRight tests)
        (.conjIntro (.conjLeft past) (Vault.includeHead (.conjRight past) (clear same l) l r)))))))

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
