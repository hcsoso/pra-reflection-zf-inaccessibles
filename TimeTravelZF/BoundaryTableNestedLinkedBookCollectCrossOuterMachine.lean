import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterTest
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
def probe (gate₀ : Program 1) : Program 3 := gate₀.apply₁ (.proj 1)

def tick (gate₀ : Program 1) (step₀ : Program 3) : Program 3 :=
  Program.ifOne (probe gate₀) (step₀.apply₃ (Program.leftCode.apply₁ (Program.leftCode.apply₁ (.proj 2)))
    (Program.rightCode.apply₁ (Program.leftCode.apply₁ (.proj 2))) (.proj 1)) (.proj 1)

def loop (gate₀ : Program 1) (step₀ : Program 3) (a j t i : Term n) :=
  Term.binary (.recNat .rightCode (tick gate₀ step₀)) i (pair (pair a j) t)

def start (gate₀ : Program 1) (step₀ : Program 3) (a j t : Term n) :
    Proof Δ (.eq (loop gate₀ step₀ a j t .zero) t) :=
  (recBase (pair (pair a j) t) .rightCode (tick gate₀ step₀)).eqTrans (pairFields.right _ _)

def probeEq (gate₀ : Program 1) (i u b : Term n) :
    Proof Δ (.eq (.app (probe gate₀) (Generate.triple i u b)) (.unary gate₀ u)) :=
  unaryComp gate₀ (.proj 1) _ (.equation (.proj 1 _))

def advanceEq (hit : Proof Δ (enabledAt gate₀ (loop gate₀ step₀ a j t i))) :
    Proof Δ (.eq (loop gate₀ step₀ a j t (.unary .succ i))
      (.ternary step₀ a j (loop gate₀ step₀ a j t i))) := by
  let u := loop gate₀ step₀ a j t i
  let b := pair (pair a j) t
  let σ := Generate.triple i u b
  have cfg := (unaryComp (Δ := Δ) .leftCode (.proj 2) σ (.equation (.proj 2 σ))).eqTrans (pairFields.left _ _)
  have arg := (unaryComp .leftCode _ σ cfg).eqTrans (pairFields.left _ _)
  have len := (unaryComp .rightCode _ σ cfg).eqTrans (pairFields.right _ _)
  exact (recStep i b .rightCode (tick gate₀ step₀)).eqTrans
    (TreeScan.Orient.selectYes ((probeEq gate₀ i u b).eqTrans hit)
      (ternaryComp step₀ _ _ (.proj 1) σ arg len (.equation (.proj 1 σ))))

def freezeEq (no : Proof Δ (enabledAt gate₀ (loop gate₀ step₀ a j t i)).neg) :
    Proof Δ (.eq (loop gate₀ step₀ a j t (.unary .succ i)) (loop gate₀ step₀ a j t i)) := by
  let u := loop gate₀ step₀ a j t i
  let b := pair (pair a j) t
  let σ := Generate.triple i u b
  have neg : Proof Δ (Formula.eq (.app (probe gate₀) σ) .one).neg :=
    .impIntro (.impElim (PRA.under _ no) ((probeEq gate₀ i u b).symmEq.eqTrans assumeEq))
  exact (recStep i b .rightCode (tick gate₀ step₀)).eqTrans
    (TreeScan.Orient.selectNo neg (.equation (.proj 1 σ)))

def invariant (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (gate₀ : Program 1) (a table t u i : Term n) :=
  Formula.conj (atBranch k init rest fallback scanner a table u)
    (.conj (Internal.lower (fst u) (fst t)) (.imp (enabledAt gate₀ u) (Internal.lower (fst u) i)))

def progress (steps : Steps k init rest fallback scanner gate₀ step₀)
    (no : Proof Δ (missed k init rest fallback a j))
    (ih : Proof Δ (invariant k init rest fallback scanner gate₀ a table t (loop gate₀ step₀ a j t i) i)) :
    Proof Δ (invariant k init rest fallback scanner gate₀ a table t
      (loop gate₀ step₀ a j t (.unary .succ i)) (.unary .succ i)) := by
  let v := loop gate₀ step₀ a j t i
  let u := loop gate₀ step₀ a j t (.unary .succ i)
  let P := enabledAt gate₀ v
  have data := Proof.conjRight ih
  refine TreeScan.Orient.split P ?_ ?_
  · have hit : Proof (P :: Δ) P := assumeEq
    have eq := advanceEq hit
    have next := steps (PRA.under P (.conjLeft ih)) (PRA.under P no) hit
    have time := replaceBound (mapOne .leftCode eq).symmEq (.refl _) (Proof.conjRight next)
    have le := Proof.impElim (PRA.under P (.conjRight data)) hit
    exact .conjIntro (shift eq.symmEq (.conjLeft next))
      (.conjIntro (extendBound (withinPrev time) (PRA.under P (.conjLeft data)))
        (.impIntro (PRA.under _ (extendBound time (incBound le)))))
  · have stop : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have eq := freezeEq stop
    exact .conjIntro (shift eq.symmEq (PRA.under P.neg (.conjLeft ih)))
      (.conjIntro (replaceBound (mapOne .leftCode eq).symmEq (.refl _) (PRA.under P.neg (.conjLeft data)))
        (.impIntro (.absurd (.impElim (PRA.under (enabledAt gate₀ u) stop)
          ((PRA.under _ (mapOne gate₀ eq.symmEq)).eqTrans assumeEq)))))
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
