import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterLegacy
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
open Theory.Compile (scanRules exactBook bookRoot bookProgram)
open Theory.Compile.TowerReplay (rules)


def promoteCut (k : Nat) (h : Proof Δ (TreeScan.enabled cutRule (scanRules k) x ctx)) :
    Proof Δ (TreeScan.enabled cutRule (rules k) x ctx) := by
  have data := cutElim (rule := scanRules k) (x := x) (g := ctx) (.conjLeft h) (.conjRight h)
  have kids := Proof.conjRight data
  have left := TreeScan.recover (Theory.Compile.TowerReplay.promote (k := k) (q := scanRules k)
    (.first .here) (Proof.conjLeft kids))
  have right := TreeScan.recover (Theory.Compile.TowerReplay.promote (k := k) (q := scanRules k)
    (.first .here) (Proof.conjRight kids))
  exact .conjIntro (.conjLeft h) ((cutTest x _ _ _ _ _ _ (.refl _) (.conjLeft h)
    (.refl _) (.refl _)).intro (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft left)
      (.conjIntro (.conjLeft right) (.conjIntro (.conjRight left) (.conjRight right))))))

def promoteKeep (k d : Nat) (h : Proof Δ (TreeScan.enabled (Keep.rule d) (scanRules k) x ctx)) :
    Proof Δ (restriction (rules k) x ctx) := by
  have info := keep d h
  exact .conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjRight info))
    (Theory.Compile.TowerReplay.promote (q := scanRules k) (.first .here)
      (.conjRight (.conjRight info))))

def either {l₀ r₀ : Program 3} {R : Formula n}
    (left : Proof Δ (.imp (.eq (.ternary l₀ x l r) .one) R))
    (right : Proof Δ (.imp (.eq (.ternary r₀ x l r) .one) R)) :
    Proof Δ (.imp (.eq (.ternary (eitherP l₀ r₀) x l r) .one) R) :=
  .impIntro (chooseCases ((branchEq l₀ r₀ x l r).symmEq.eqTrans assumeEq)
    (PRA.under _ left) (PRA.under _ right))

def stopKeep {R : Formula n} (d : Nat)
    (no : Proof Δ (enabledAt (Read.gate (rules k)) u).neg)
    (eq : Proof Δ (.eq (TreeScan.ctx (Read.subject u)) (Read.context u))) :
    Proof Δ (.imp (.eq (branchValue (Keep.rule d) (scanRules k) (Read.subject u)) .one) R) :=
  .impIntro (.absurd (.impElim (PRA.under _ no) ((Read.detect _ _).give
    (promoteKeep k d (.conjIntro (PRA.under _ eq) assumeEq)))))

def top {R : Formula n}
    (off : Proof Δ (exhausted (rules k) u))
    (tree : Proof Δ (TreeScan.provesAt (scanRules k) (Read.subject u) (Read.context u)))
    (normal : Proof Δ (.imp (TreeScan.provesAt Replace.scanner (Read.subject u) (Read.context u)) R))
    (paths : Theory.Compile.TowerReplay.Cases k Δ (Read.subject u) (Read.context u) R) : Proof Δ R := by
  let x := Read.subject u
  let l := Term.unary (TreeScan.scan (scanRules k)) (lhs x)
  let r := Term.unary (TreeScan.scan (scanRules k)) (rhs x)
  have parts := TreeScan.recover tree
  have eq := Proof.conjLeft parts
  refine branchCases (a := Library.legacy)
    (b := eitherP (exactBook k) (eitherP (Keep.rule 1) (eitherP (Keep.rule 2) cutRule)))
    (x := x) (.conjRight parts) ?_ (either (l := l) (r := r) ?_
      (either (stopKeep 1 (.conjLeft off) eq) (either (stopKeep 2 (.conjLeft off) eq) ?_)))
  · exact .impIntro (.impElim (PRA.under _ normal) (TreeScan.enter
      ((Library.legacyEq x l r).symmEq.eqTrans assumeEq) (PRA.under _ eq)))
  · have use := paths [] _ .here (Theory.Compile.TowerReplay.valid k)
    refine .impIntro (.impElim (PRA.under _ use) ?_)
    have root : Proof (Formula.eq (.ternary (exactBook k) x l r) .one :: Δ) (.eq x (bookRoot k)) :=
      .conjLeft (gateElim (c := constNat 3 1) (currentEq x l r)
        (unaryComp lowerCode _ _ (ClosedUse.constEq (bookProgram k) _)) assumeEq)
    exact Theory.Compile.TowerReplay.pointCase .here root (PRA.under _ eq)
  · exact .impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight off)))
      (promoteCut k (.conjIntro (PRA.under _ eq) assumeEq))))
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
