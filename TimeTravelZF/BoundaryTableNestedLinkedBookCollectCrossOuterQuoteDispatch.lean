import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterQuoteObject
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
namespace Quoted
open Theory.Compile.TowerReplay (rules)
open TreeScan.Library
open Aux
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {site : Site} {o m : Nat}
variable {A₀ B₀ : Aux.F} {t₀ t₁ : Aux.Tree}

def split (at₀ : At k Δ u ⟨.split A₀ B₀ t₀ t₁,o,m,Γ⟩) :
    Proof Δ (ruleAt splitRule (rules k.pred) u) := by
  have ok := at₀.valid
  simp only [Site.Valid,Aux.Replay.Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have eb := Encode.ident (Δ := Δ) (form B₀)
  have pairEq := Encode.join ea eb
  have shape := Encode.cell 2 (Encode.tag 4 pairEq) at₀.same
    (Encode.tip ea (Encode.cons (Encode.tag 8 ea) at₀.same))
    (Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same))
  let a := val (n := n) (form A₀)
  let b := val (n := n) (form B₀)
  let g := Read.context u
  let l := clashCell a (deniedCtx a g)
  let r := clashCell b (deniedCtx b g)
  have key := cellArgument (Δ := Δ) (.numeral 2) 4 (pair a b) g l r
  exact onCell (at₀.eq.eqTrans shape)
    ((splitTest (TreeScan.terminal a b g) a b g _ _
      (leftField key) (rightField key) (cellContext _ _ _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro (Encode.presentAt at₀.same ma ea)
        (.conjIntro (Encode.presentAt at₀.same mb eb)
          (Encode.presentAt at₀.same no (Encode.tag 8 (Encode.tag 9 pairEq)))))))

def remaining : Aux.Tree → Prop
  | .cut .. | .keep .. | .clash .. | .unpack .. | .split .. | .doubleNeg ..
  | .witness .. | .instanceAt .. => False
  | _ => True

def dispatch {R : Formula n} (at₀ : At k Δ u site) (off : Proof Δ (Scan.exhausted (rules k.pred) u))
    (more : remaining site.tree → Proof Δ R) : Proof Δ R := by
  obtain ⟨tree,o,m,Γ⟩ := site
  cases tree
  case cut => exact .absurd (.impElim (.conjLeft (.conjRight off)) (cut at₀))
  case keep => exact .absurd (.impElim (.conjLeft off) (keep at₀))
  case clash => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight off))) (clash at₀))
  case unpack => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight (.conjRight off)))) (unpack at₀))
  case split => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight
    (.conjRight off)))))) (split at₀))
  case witness => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight (.conjRight
    (.conjRight off))))) (witness at₀))
  case instanceAt => exact .absurd (.impElim (.conjRight (.conjRight (.conjRight (.conjRight
    (.conjRight (.conjRight off)))))) (instanceAt at₀))
  case doubleNeg => exact False.elim at₀.valid.1
  all_goals exact more trivial

end Quoted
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
