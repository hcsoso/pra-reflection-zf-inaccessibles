import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterTop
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
open Read (subject)

/-- The caller may use the checked residual state for every case.
The path cases include the root of the permanent-boundary proof. -/
structure Cases (k : Nat) (Δ : List (Formula n)) (u : Term n) (R : Formula n) where
  arithmetic : Links.ArithmeticCases Δ (subject u) (Read.context u) R
  leaf : ∀ {q : Program 3} (br : Replace.Branch q), Terminal br →
    Proof Δ (.imp (ruleAt q Replace.scanner u) R)
  books : Library.Cases Δ (subject u) (Read.context u) R
  tower : Theory.Compile.TowerReplay.Cases k.pred Δ (subject u) (Read.context u) R

variable {goal₀ : Formula n}

def Cases.under (C : Cases k Δ u goal₀) (A : Formula n) : Cases k (A :: Δ) u goal₀ where
  arithmetic e h v := PRA.under A (C.arithmetic e h v)
  leaf b h := PRA.under A (C.leaf b h)
  books e h := PRA.under A (C.books e h)
  tower p z h v := PRA.under A (C.tower p z h v)

def basic (off : Proof Δ (exhausted (rules k.pred) u))
    (cases₀ : Cases k Δ u goal₀) :
    Proof Δ (.imp (TreeScan.provesAt Replace.scanner (subject u) (Read.context u)) goal₀) :=
  .impIntro (legacy (PRA.under _ off) (.logical (.premise .zero))
    (fun e h v => PRA.under _ (cases₀.arithmetic e h v))
    (fun br h => PRA.under _ (cases₀.leaf br h)))

def resolve (old : Proof Δ (atBranch k init rest fallback (rules k.pred) a table u))
    (off : Proof Δ (exhausted (rules k.pred) u))
    (cases₀ : Cases k Δ u goal₀) : Proof Δ goal₀ := by
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have tree := Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight site)))))
  have previous := basic off cases₀
  refine Theory.Compile.TowerReplay.casesAt tree (.impIntro ?_) (.impIntro ?_) cases₀.tower
  · exact top (PRA.under _ off) (.logical (.premise .zero)) (PRA.under _ previous)
      (fun p z h v => PRA.under _ (cases₀.tower p z h v))
  · exact Library.cases (.logical (.premise .zero)) (PRA.under _ previous)
      (fun e h => PRA.under _ (cases₀.books e h))

def residual (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j t : Term n) :=
  (handler k init rest fallback (rules k.pred)).run a j t

def after (old : Proof Δ (atBranch k init rest fallback (rules k.pred) a table t))
    (no : Proof Δ (missed k init rest fallback a j))
    (close : let u := residual k init rest fallback a j t
             Proof Δ (atBranch k init rest fallback (rules k.pred) a table u) →
             Proof Δ (Internal.lower (fst u) (fst t)) →
             Proof Δ (exhausted (rules k.pred) u) → Cases k Δ u goal₀) :
    Proof Δ goal₀ := by
  have final := Proof.impElim (.impElim (proof a table j t) old) no
  have branch := Proof.conjLeft final
  have data := Proof.conjRight final
  exact resolve branch (.conjRight data) (close branch (.conjLeft data) (.conjRight data))

def towerInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law k init rest fallback (rules k.pred) (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact proof _ _ _ _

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
