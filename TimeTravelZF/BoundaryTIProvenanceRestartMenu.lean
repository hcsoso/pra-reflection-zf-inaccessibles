import TimeTravelZF.BoundaryTIProvenanceRestartReduce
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

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace DispatchAll
variable {gate₀ : Program 1} {step₀ : Program 3}

namespace Restarted
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded (Model)
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.DispatchAll renaming Steps → stepsFor, transport → shiftPackedStep, missed → missedFor, reduce → reduceFor
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry renaming register → registerFor
variable {M : Model}

structure Handler (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) where
  gate : Program 1
  program : Program 3
  correct : stepsFor M k init rest fallback scanner gate program

namespace Handler
variable (l₀ r₀ : Handler M k init rest fallback scanner)

def union : Program 1 := Program.ifOne l₀.gate l₀.gate r₀.gate

def route : Program 3 :=
  Program.ifOne (l₀.gate.apply₁ (.proj 2)) l₀.program r₀.program

def testEq (a j u : Term n) :
    Proof Δ (.eq (.app (l₀.gate.apply₁ (.proj 2)) (Generate.triple a j u)) (.unary l₀.gate u)) :=
  unaryComp _ _ _ (.equation (.proj 2 _))

def skip (miss : Proof Δ (enabledAt l₀.gate u).neg) :
    Proof Δ (.eq (.unary (union l₀ r₀) u) (.unary r₀.gate u)) :=
  TreeScan.Orient.selectNo miss (.refl _)

def first : Handler M k init rest fallback scanner where
  gate := union l₀ r₀
  program := route l₀ r₀
  correct := by
    intro m Γ a table j t old no hit
    let P := enabledAt l₀.gate t
    refine TreeScan.Orient.split P ?_ ?_
    · have yes : Proof (P :: Γ) P := .logical (.premise .zero)
      exact shiftPackedStep M (TreeScan.Orient.selectYes ((testEq l₀ a j t).eqTrans yes) (.refl _))
        (l₀.correct (PRA.under P old) (PRA.under P no) yes)
    · have miss : Proof (P.neg :: Γ) P.neg := .logical (.premise .zero)
      have neg : Proof (P.neg :: Γ)
          (Formula.eq (.app (l₀.gate.apply₁ (.proj 2)) (Generate.triple a j t)) .one).neg :=
        .impIntro (.impElim (PRA.under _ miss) ((testEq l₀ a j t).symmEq.eqTrans assumeEq))
      have yes := (skip l₀ r₀ miss).symmEq.eqTrans (PRA.under P.neg hit)
      exact shiftPackedStep M (TreeScan.Orient.selectNo neg (.refl _))
        (r₀.correct (PRA.under P.neg old) (PRA.under P.neg no) yes)

def left (hit : Proof Δ (enabledAt l₀.gate u)) :
    Proof Δ (enabledAt (first l₀ r₀).gate u) :=
  TreeScan.Orient.selectYes hit hit

def right (hit : Proof Δ (enabledAt r₀.gate u)) :
    Proof Δ (enabledAt (first l₀ r₀).gate u) := by
  let P := enabledAt l₀.gate u
  refine TreeScan.Orient.split P (left l₀ r₀ (.logical (.premise .zero))) ?_
  exact (skip l₀ r₀ (.logical (.premise .zero))).eqTrans (PRA.under P.neg hit)

def remaining (no : Proof Δ (enabledAt (first l₀ r₀).gate u).neg) :
    Proof Δ (.conj (enabledAt l₀.gate u).neg (enabledAt r₀.gate u).neg) :=
  .conjIntro (.impIntro (.impElim (PRA.under _ no) (left l₀ r₀ (.logical (.premise .zero)))))
    (.impIntro (.impElim (PRA.under _ no) (right l₀ r₀ (.logical (.premise .zero)))))

def run (a j t : Term n) := loop l₀.gate l₀.program a j t j

def finish (old : Proof Δ (registerFor M k init rest fallback scanner a table t))
    (no : Proof Δ (missedFor M k init rest fallback a j)) :
    let u := l₀.run a j t
    Proof Δ (.conj (registerFor M k init rest fallback scanner a table u)
      (.conj (Internal.lower (fst u) (fst t)) (enabledAt l₀.gate u).neg)) :=
  reduceFor M l₀.correct old no


def fromProof {gate : Program 1} {prog : Program 3}
    (h : stepsFor M k init rest fallback scanner gate prog) :
    Handler M k init rest fallback scanner := ⟨gate,prog,h⟩

open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Induction.Provenance.Restart.BaseSteps renaming read → packed_readStep, pairs → packed_pairStep, binder → packed_bindStep, cut → packed_cutStep, invoke → packed_invokeStep, clash → packed_clashStep, replace → packed_replaceStep, insert → packed_insertStep

def direct (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Handler M k init rest fallback scanner :=
  first (fromProof (packed_readStep M)) (first (fromProof (packed_cutStep M))
    (first (fromProof (packed_pairStep M)) (first (fromProof (packed_bindStep M))
    (first (fromProof (packed_replaceStep M)) (fromProof (packed_insertStep M))))))

def structural (M : Model) (j : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Handler M (j+1) init rest fallback scanner :=
  first (direct M (j+1) init rest fallback scanner)
    (first (fromProof (packed_clashStep M j init rest fallback scanner))
      (first (fromProof (packed_invokeStep M j .split)) (fromProof (packed_invokeStep M j .inst))))

end Handler
end Restarted
end DispatchAll

end Reentry
end Shared
end Collect
end Permit
end Loaded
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
