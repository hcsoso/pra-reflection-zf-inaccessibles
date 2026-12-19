import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterInvokeCode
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
namespace Handler
def logical (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  first (Invoke.handler .split) (first (Invoke.handler .inst) (withCut k init rest fallback))

def pendingLeaf {q : Program 3} : Replace.Branch q → Prop
  | .split | .inst => False
  | br => afterCut br

def logicalCases {R : Formula n}
    (old : Proof Δ (atBranch k init rest fallback Replace.scanner a table u))
    (no : Proof Δ (enabledAt (logical k init rest fallback).gate u).neg)
    (arith : Links.ArithmeticCases Δ (snd (Replay.headPair (snd (snd u))))
      (fst (Replay.inputs (snd (snd u)))) R)
    (other : ∀ {q : Program 3} (br : Replace.Branch q), pendingLeaf br →
      Proof Δ (.imp (ruleAt q Replace.scanner u) R)) : Proof Δ R := by
  have miss := remaining _ _ no
  have second := remaining _ _ (Proof.conjRight miss)
  refine cutCases old (.conjRight second) arith ?_
  intro q br still
  match br with
  | .split => exact prohibit (excludes splitRule Replace.scanner (.conjLeft miss))
  | .inst => exact prohibit (excludes Inst.rule Replace.scanner (.conjLeft second))
  | .cut | .clash | .keep .. | .single | .freshKeep | .inserted | .unpack | .witness => exact False.elim still
  | .freshLeaf => exact other .freshLeaf trivial
  | .diagonal => exact other .diagonal trivial
  | .axiomLeaf j lt => exact other (.axiomLeaf j lt) trivial
  | .symmetry => exact other .symmetry trivial
  | .congrEq => exact other .congrEq trivial
  | .congrMem => exact other .congrMem trivial
  | .trans => exact other .trans trivial
  | .edge => exact other .edge trivial
  | .roof => exact other .roof trivial
  | .insert => exact other .insert trivial
  | .collection => exact other .collection trivial
  | .raw => exact other .raw trivial
  | .join => exact other .join trivial


def residualAt (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j t : Term n) :=
  (logical k init rest fallback).run a j t

def logicalLaw (k : Nat) (init : Program 1) (rest fallback : Program 3) (a table j t : Term n) :=
  let u := residualAt k init rest fallback a j t
  Formula.imp (atBranch k init rest fallback Replace.scanner a table t)
    (.imp (missed k init rest fallback a j)
      (.conj (atBranch k init rest fallback Replace.scanner a table u)
        (.conj (Internal.lower (fst u) (fst t)) (enabledAt (logical k init rest fallback).gate u).neg)))

def logicalInPRA (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (logicalLaw k init rest fallback (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro ((logical k init rest fallback).finish
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
end Handler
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
