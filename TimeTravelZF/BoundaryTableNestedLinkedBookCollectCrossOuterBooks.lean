import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRead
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
namespace Read
open Aux.Replay.Numeric.Source.Clause (symmClosed congrClosed)
open Theory.Compile.TowerReplay (rules)

def statement (k : Nat) (init : Program 1) (rest fallback test : Program 3) : Formula 0 :=
  .all (.all (.all (.all (law k init rest fallback test (.var 3) (.var 2) (.var 1) (.var 0)))))

def closedInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3)
    {A : Aux.F} (d : Aux.Replay.Numeric.Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d) :
    Proof [] (statement k init rest fallback (ClosedUse.rule d)) := by
  unfold statement
  repeat apply Proof.allIntro
  exact link k (closed k d j lt same) _ _ _ _

def savedInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (d : Replace.Saved) (j : Nat) (lt : j < 13) (same : Library.book j = Library.saved d) :
    Proof [] (statement k init rest fallback d.gateP) := by
  unfold statement
  repeat apply Proof.allIntro
  exact link k (saved k d j lt same) _ _ _ _

def diagonalInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof [] (statement k init rest fallback (ClosedUse.rule Source.diagonalLeaf)) :=
  closedInPRA k init rest fallback Source.diagonalLeaf 0 (by decide) rfl

def symmetryInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof [] (statement k init rest fallback (ClosedUse.rule symmClosed)) :=
  closedInPRA k init rest fallback symmClosed 1 (by decide) rfl

def congrEqInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof [] (statement k init rest fallback (ClosedUse.rule (congrClosed .eq))) :=
  closedInPRA k init rest fallback (congrClosed .eq) 2 (by decide) rfl

def congrMemInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof [] (statement k init rest fallback (ClosedUse.rule (congrClosed .mem))) :=
  closedInPRA k init rest fallback (congrClosed .mem) 3 (by decide) rfl

def rawInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof [] (statement k init rest fallback Replace.rawBook.gateP) :=
  savedInPRA k init rest fallback Replace.rawBook 4 (by decide) rfl

def joinInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof [] (statement k init rest fallback Replace.joinBook.gateP) :=
  savedInPRA k init rest fallback Replace.joinBook 5 (by decide) rfl

def axiomInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) (j : Nat) (lt : j < 7) :
    Proof [] (statement k init rest fallback (ClosedUse.rule (Ax.leaf j))) :=
  closedInPRA k init rest fallback (Ax.leaf j) (j+6) (by omega) rfl

def possible {q : Program 3} : Replace.Branch q → Prop
  | .diagonal | .symmetry | .congrEq | .congrMem | .raw | .join | .axiomLeaf .. => False
  | .keep .. | .single | .freshKeep | .inserted => False
  | _ => True

def denied {test : Program 3} {R : Formula n}
    (no : Proof Δ (enabledAt (gate (rules k)) u).neg)
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ (ruleAt test Replace.scanner u) →
      Proof Γ (accepts (rules k) u)) :
    Proof Δ (.imp (ruleAt test Replace.scanner u) R) :=
  .impIntro (.absurd (.impElim (PRA.under _ no)
    ((detect (rules k) u).give (proof (.logical (.premise .zero))))))

def remaining {R : Formula n}
    (no : Proof Δ (enabledAt (gate (rules k)) u).neg)
    (other : ∀ {q : Program 3} (br : Replace.Branch q), possible br →
      Proof Δ (.imp (ruleAt q Replace.scanner u) R)) :
    Replace.BranchProofs Replace.scanner Δ (subject u) (context u) R := by
  intro q br
  match br with
  | .diagonal => exact denied no (closed k Source.diagonalLeaf 0 (by decide) rfl)
  | .symmetry => exact denied no (closed k symmClosed 1 (by decide) rfl)
  | .congrEq => exact denied no (closed k (congrClosed .eq) 2 (by decide) rfl)
  | .congrMem => exact denied no (closed k (congrClosed .mem) 3 (by decide) rfl)
  | .raw => exact denied no (saved k Replace.rawBook 4 (by decide) rfl)
  | .join => exact denied no (saved k Replace.joinBook 5 (by decide) rfl)
  | .axiomLeaf j lt => exact denied no (closed k (Ax.leaf j) (j+6) (by omega) rfl)
  | .keep d _ _ => exact denied no (fun h => promote k (keep d h))
  | .single => exact denied no (fun h => promote k (single h))
  | .freshKeep => exact denied no (fun h => promote k (fresh h))
  | .inserted => exact denied no (fun h => promote k (inserted h))
  | .clash => exact other .clash trivial
  | .cut => exact other .cut trivial
  | .unpack => exact other .unpack trivial
  | .split => exact other .split trivial
  | .witness => exact other .witness trivial
  | .freshLeaf => exact other .freshLeaf trivial
  | .inst => exact other .inst trivial
  | .trans => exact other .trans trivial
  | .edge => exact other .edge trivial
  | .roof => exact other .roof trivial
  | .insert => exact other .insert trivial
  | .collection => exact other .collection trivial
end Read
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
