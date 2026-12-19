import TimeTravelZF.BoundaryTIProvenanceRestartMenu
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

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart (grown available payload packed openPacked tapeEq strict)
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming policyAt → blockPolicy
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck

def finished (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (h : Handler M k init rest fallback scanner) (a table t j : Term n) :=
  let u := h.run a j t
  Formula.conj (registerFor M k init rest fallback scanner a table u)
    (.conj (Internal.lower (fst u) (fst t)) (enabledAt h.gate u).neg)

def block (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (h : Handler M k init rest fallback scanner)
    (p : Term n) (src : Row n) (tags extra table t j : Term n) :=
  let a := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.payload p src tags extra
  Formula.imp (TimeTravelZF.Inaccessible.Induction.Provenance.Restart.available k (header (M.input k p)) src tags)
    (.imp (registerFor M k init rest fallback scanner a table t)
    (.imp (TimeTravelZF.Inaccessible.Induction.Provenance.Restart.grown M k (blockPolicy M k init rest fallback) p src tags extra (.unary .succ j)).neg
      (finished M k init rest fallback scanner h a table t (.unary .succ j))))

def blockProof (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (h : Handler M k init rest fallback scanner)
    (p : Term n) (src : Row n) (tags extra table t j : Term n) :
    Proof Δ (block M k init rest fallback scanner h p src tags extra table t j) := by
  let pol := blockPolicy M k init rest fallback
  let A := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.available k (header (M.input k p)) src tags
  let B := registerFor M k init rest fallback scanner (TimeTravelZF.Inaccessible.Induction.Provenance.Restart.payload p src tags extra) table t
  let C := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.grown M k pol p src tags extra (.unary .succ j)
  let D := Inputs.passes (blockCheck k pol) (.unary .succ j) (TimeTravelZF.Inaccessible.Induction.Provenance.Restart.packed M k p src tags extra)
  refine .impIntro (.impIntro (.impIntro (Handler.finish h (.logical (.premise (.succ .zero))) ?_)))
  refine .impIntro (.impElim (A := C) (.logical (.premise (.succ .zero))) ?_)
  let Γ := D :: C.neg :: B :: A :: Δ
  have base : Proof Γ A := .logical (.premise (.succ (.succ (.succ .zero))))
  have pass : Proof Γ D := .logical (.premise .zero)
  have booted := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.openPacked pol extra base
  have first := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.tapeEq (Proof.conjLeft booted)
  have last := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reached pass
  have r := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.switch (Proof.conjRight (Proof.conjRight booted)) (.conjLeft (.conjLeft last))
  have ext := TimeTravelZF.Inaccessible.Induction.properDistance (Proof.conjRight last)
  exact .conjIntro r (.conjIntro (Permanent.legal (.conjLeft r))
    ((mapTwo Inaccessible.proper first.symmEq (.refl _)).eqTrans ext))

def blockInPRA (M : Model) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (h : Handler M k init rest fallback scanner) :
    Proof [] (Formula.close 7 (block M k init rest fallback scanner h (.var 0)
      (Generate.decode (.var 1)) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  Proof.close (blockProof M k init rest fallback scanner h _ _ _ _ _ _ _)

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
