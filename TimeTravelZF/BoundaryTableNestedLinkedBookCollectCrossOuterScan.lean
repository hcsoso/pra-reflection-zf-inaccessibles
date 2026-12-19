import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGenericInst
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

def start (mode : Invoke.Kind) (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (hit : Proof Δ (ruleAt (Invoke.rule mode) scanner u)) :
    Proof Δ (strong k init rest fallback scanner a table (Invoke.beginAt mode u)) := by
  cases mode with
  | split => exact Invoke.split (.conjLeft old) (.conjRight old) hit
  | inst => exact inst (.conjLeft old) (.conjRight old) hit

def invoke (mode : Invoke.Kind) : Handler k init rest fallback scanner where
  gate := ruleGate (Invoke.rule mode) scanner
  program := Invoke.program mode k init rest fallback
  correct := by
    intro m Γ a table j t old no hit
    exact transport (Invoke.equation mode k init rest fallback a j t)
      (Invoke.finish (start mode old ((detect (Invoke.rule mode) scanner t).take hit)) (Invoke.stamp mode t) no)

def handler (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Handler k init rest fallback scanner :=
  Handler.first Read.handler (Handler.first Cut.handler (Handler.first Handler.clashes
    (Handler.first Handler.pairs (Handler.first binder (Handler.first (invoke .split) (invoke .inst))))))

def exhausted (scanner : Program 3) (u : Term n) :=
  Formula.conj (enabledAt (Read.gate scanner) u).neg
    (.conj (ruleAt cutRule scanner u).neg (.conj (ruleAt clashRule scanner u).neg
    (.conj (ruleAt unpackRule scanner u).neg (.conj (ruleAt witnessRule scanner u).neg
    (.conj (ruleAt splitRule scanner u).neg (ruleAt Inst.rule scanner u).neg)))))

def eliminate (off : Proof Δ (enabledAt (handler k init rest fallback scanner).gate u).neg) :
    Proof Δ (exhausted scanner u) := by
  have a₀ := Handler.remaining _ _ off
  have a₁ := Handler.remaining _ _ (Proof.conjRight a₀)
  have a₂ := Handler.remaining _ _ (Proof.conjRight a₁)
  have a₃ := Handler.remaining _ _ (Proof.conjRight a₂)
  have a₄ := Handler.remaining _ _ (Proof.conjRight a₃)
  have a₅ := Handler.remaining _ _ (Proof.conjRight a₄)
  exact .conjIntro (.conjLeft a₀) (.conjIntro (Handler.excludes cutRule scanner (.conjLeft a₁))
    (.conjIntro (Handler.excludes clashRule scanner (.conjLeft a₂))
    (.conjIntro (Handler.excludes unpackRule scanner (.conjLeft a₃))
    (.conjIntro (Handler.excludes witnessRule scanner (.conjLeft a₄))
    (.conjIntro (Handler.excludes splitRule scanner (.conjLeft a₅))
      (Handler.excludes Inst.rule scanner (.conjRight a₅)))))))

def law (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table j t : Term n) :=
  let h := handler k init rest fallback scanner
  let u := h.run a j t
  Formula.imp (atBranch k init rest fallback scanner a table t)
    (.imp (missed k init rest fallback a j)
      (.conj (atBranch k init rest fallback scanner a table u)
        (.conj (Internal.lower (fst u) (fst t)) (exhausted scanner u))))

def proof (a table j t : Term n) :
    Proof Δ (law k init rest fallback scanner a table j t) := by
  let P := atBranch k init rest fallback scanner a table t
  let Q := missed k init rest fallback a j
  have old : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have no : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
  have done := (handler k init rest fallback scanner).finish old no
  have tail := Proof.conjRight done
  exact .impIntro (.impIntro (.conjIntro (.conjLeft done) (.conjIntro (.conjLeft tail)
    (eliminate (.conjRight tail)))))

def runInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law k init rest fallback scanner (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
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
