import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterTower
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
/-- A quoted node has the same continuation interface in either catalogue. -/
structure At (k : Nat) (Δ : List (Formula n)) (u : Term n) (site : Site) where
  eq : Proof Δ (.eq (Read.subject u) (code site))
  same : Proof Δ (.eq (val (Encode.env site.gamma)) (Read.context u))
  valid : site.Valid
  child : ∀ {side : Bool} {z : Site}, Reach site [side] z →
    Proof Δ (TreeScan.provesAt (rules k.pred) (code z) (val (Encode.env z.gamma)))

def ordinary {p : List Bool} (idx : Nat) (lt : idx < 13)
    (path : Reach (startAt idx) p site) (ok : site.Valid)
    (h : Proof Δ (.conj (.eq (Read.subject u) (Library.address (idx,p)))
      (.eq (TreeScan.ctx (Read.subject u)) (Read.context u)))) : At k Δ u site := by
  have eq := (Proof.conjLeft h).eqTrans (Encode.exactAddress path)
  exact ⟨eq, ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight h),
    ok, fun edge => Theory.Compile.TowerReplay.fromLibrary k.pred (Encode.accept lt (path.append edge))⟩

def tower {p : List Bool} (path : Reach (Theory.Compile.TowerReplay.start k.pred) p site)
    (ok : site.Valid)
    (h : Proof Δ (.conj (.eq (Read.subject u) (code site))
      (.eq (Read.context u) (val (Encode.env site.gamma))))) : At k Δ u site :=
  ⟨.conjLeft h, (Proof.conjRight h).symmEq, ok,
    fun edge => Theory.Compile.TowerReplay.accept (path.append edge)⟩

def onCell {test : Program 3} {s₀ instr₀ : Term n}
    (eq : Proof Δ (.eq x (Stock.cellTerm s₀ instr₀ ctx l r)))
    (passed : Proof Δ (.eq (.ternary test (Stock.cellTerm s₀ instr₀ ctx l r)
      (.unary (TreeScan.scan scanner) l) (.unary (TreeScan.scan scanner) r)) .one)) :
    Proof Δ (TreeScan.enabled test scanner x ctx) := by
  have le := (mapOne .leftCode (mapOne .rightCode (mapOne .pred eq))).eqTrans (cellLeft _ _ _ _ _)
  have re := (mapOne .rightCode (mapOne .rightCode (mapOne .pred eq))).eqTrans (cellRight _ _ _ _ _)
  exact .conjIntro ((ctxMap eq).eqTrans (cellContext _ _ _ _ _))
    ((mapThree test eq (mapOne (TreeScan.scan scanner) le)
      (mapOne (TreeScan.scan scanner) re)).eqTrans passed)

def unary {tag : Nat} {principal child : Program 2}
    (eq : Proof Δ (.eq x (unaryCell tag a ctx l)))
    (ef : Proof Δ (.eq (.binary principal a ctx) f))
    (ec : Proof Δ (.eq (.binary child a ctx) c))
    (hit : Proof Δ (present ctx f))
    (ok : Proof Δ (TreeScan.provesAt scanner l c)) :
    Proof Δ (TreeScan.enabled (unaryRule tag principal child) scanner x ctx) :=
  onCell eq ((unaryTest tag principal child (unaryCell tag a ctx l) a ctx l _ _ f c
    (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) ef ec).intro
    (.conjIntro (.refl _) (.conjIntro hit (TreeScan.recover ok))))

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
