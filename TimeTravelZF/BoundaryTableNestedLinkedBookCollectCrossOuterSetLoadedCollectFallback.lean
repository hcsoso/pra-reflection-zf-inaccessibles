import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectDispatch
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

def keyAt (u : Term n) :=
  selectedKey (fst (fst (clauses u))) (fst (snd (clauses u))) (fst (snd (snd (clauses u))))

def waitingAt (u : Term n) := Formula.eq (Annotation.left (note (keyAt u))) .zero

def exclude (k : Nat) (r : Term n) (zero : Proof Δ (waitingAt u)) (no : Proof Δ (skipped u)) :
    Proof Δ (specialRow k (note (keyAt u)) r).neg := by
  let t := note (keyAt u)
  have first := Proof.conjLeft no
  have second := Proof.conjLeft (Proof.conjRight no)
  have more := Proof.conjRight (Proof.conjRight no)
  have six : Proof Δ (identifies .roofs (sourceF r) (Annotation.frame t)).neg :=
    .impIntro (.impElim (PRA.under _ first) (.conjIntro (PRA.under _ zero)
      (modeOfKind .roofs (.logical (.premise .zero)))))
  have seven : Proof Δ (boundary k t r).neg := by
    apply Proof.impIntro
    have row : Proof (boundary k t r :: Δ) (boundary k t r) := .logical (.premise .zero)
    exact .impElim (PRA.under _ second) (.conjIntro (PRA.under _ zero)
      (modeOfKind .collection (.impElim (.conjLeft row) (PRA.under _ six))))
  have eight : Proof Δ (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)).neg :=
    .impIntro (.impElim (PRA.under _ (.conjLeft more)) (.conjIntro (PRA.under _ zero)
      (tagMode (j₀ := 7) (.logical (.premise .zero)))))
  apply Proof.impIntro
  have row : Proof (specialRow k t r :: Δ) (specialRow k t r) := .logical (.premise .zero)
  have later₀ := Proof.impElim row (PRA.under _ seven)
  exact .impElim (PRA.under _ (.conjRight more)) (.conjIntro (PRA.under _ zero)
    (tagMode (j₀ := 8) (.impElim (.conjLeft later₀) (PRA.under _ eight))))

def ordinaryAt (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (policyAt k init rest fallback) g (clock u)
  let z := keyAt u
  Safe.routes (header g).budget (snapshot k src.log src.board) (snd (papers u)) (note z) (refAt (fst z))

def fallbackRoutes (old : Proof Δ (state k init rest fallback scanner a table u))
    (zero : Proof Δ (waitingAt u)) (no : Proof Δ (skipped u)) :
    Proof Δ (ordinaryAt k init rest fallback a u) := by
  have data := Proof.conjLeft (Proof.conjLeft old)
  have labels₀ := Proof.conjLeft (Proof.conjLeft data)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight labels₀))
  have checked := Proof.conjLeft (Proof.conjRight data)
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext checked deny))
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  exact legacy (.conjRight safe) hit zero (Permit.choose safe hit zero)
    (exclude k (refAt (fst (keyAt u))) zero no)

def fallbackInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.imp
      (.conj (state k init rest fallback scanner (.var 2) (.var 1) (.var 0))
        (.conj (waitingAt (.var 0)) (skipped (.var 0))))
      (ordinaryAt k init rest fallback (.var 2) (.var 0)))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  exact fallbackRoutes (scanner := scanner) (table := .var 1) (.conjLeft (.logical (.premise .zero)))
    (.conjLeft (.conjRight (.logical (.premise .zero)))) (.conjRight (.conjRight (.logical (.premise .zero))))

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
