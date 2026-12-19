import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossSegment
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
namespace Answer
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
namespace Queue
open Left.Register (clock papers localData clauses)

def arrival (k : Nat) (pol : Program 3) (a i w args certs f : Term n) :=
  let g := SourceBudget.input k a
  let z := selectedKey args certs f
  Formula.conj (Selected.linked k pol g i z)
    (matchAt k w f z (Batch.Mixed.now k pol g (.unary .succ i)))

def directArrival
    (pre : Proof Δ (Service.armed k init rest fallback scanner a i table log labels shelf
      (Synthesis.request args certs f log shelf origin)))
    (ins : Proof Δ (Synthesis.inputs k init rest fallback a i table log labels w shelf args vals certs f)) :
    Proof Δ (arrival k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i w args certs f) := by
  let Z := Formula.eq (Annotation.left (note (selectedKey args certs f))) .zero
  have ready := Proof.conjLeft ins
  have rows := Proof.conjLeft ready
  have chk := Proof.conjLeft (Proof.conjRight ready)
  have neg := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have pos := Proof.conjRight (Proof.conjRight (Proof.conjRight ins))
  refine TreeScan.Orient.split Z ?_ ?_
  · have zero : Proof (Z :: Δ) Z := assumeEq
    have cmd : Proof (Z :: Δ) (.eq (Synthesis.request args certs f log shelf origin)
        (Term.ternary .ifZero .zero _ _)) :=
      mapThree .ifZero zero (.refl _) (.refl _)
    have h := Service.runArmed (PRA.under Z pre) (PRA.under Z rows) (PRA.under Z chk)
      (PRA.under Z neg) (PRA.under Z pos) zero (cmd.eqTrans (zeroBranch _ _))
    have landed := Proof.conjLeft h
    exact .conjIntro (.conjLeft landed) (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight landed)))))
  · have nz : Proof (Z.neg :: Δ) Z.neg := .logical (.premise .zero)
    have arm := PRA.under Z.neg pre
    have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight arm))
    have q := (Proof.conjRight (Proof.conjRight (Proof.conjRight arm))).eqTrans
      ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    have step := Returning.rebuild q (.conjLeft arm) (.conjLeft (.conjRight arm)) grade
      (PRA.under Z.neg rows) (PRA.under Z.neg neg)
    exact .conjIntro (.conjLeft step) (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight step)))))

def redirectNonzero {T : Program 3} {next : Term n}
    (pre : Proof Δ (Service.Redirected.armed k init rest fallback scanner T a i table log labels shelf next))
    (ins : Proof Δ (Synthesis.inputs k init rest fallback a i table log labels w shelf args vals certs f))
    (nxt : Proof Δ (.eq next (Control.callState args certs f log shelf)))
    :
    Proof Δ (arrival k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i w args certs f) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  have ready₀ := Proof.conjLeft ins
  have rows := Proof.conjLeft ready₀
  have neg := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have q := Redirect.change (Proof.conjRight (Proof.conjRight (Proof.conjRight pre))) nxt
  let v := Batch.Mixed.reg k pol g i
  have passed := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft pre))
  have cmd := Redirect.arrive (g := g) (i := i) (f := f) (ctx := args) (cs := certs)
    (cmd := Carrier.issue true k) q (Returning.emitEq k (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) (.zero 3)) _ _ _ _)
    ((Carrier.issueEq true k i v g args certs f log shelf).eqTrans
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (Carrier.valueEq true) (.refl _))))
    passed (.conjLeft (Batch.Mixed.reached passed)) grade rows neg
  have step := Returning.fromLinked (.conjLeft cmd) (.conjRight cmd) (.conjLeft pre)
    (.conjLeft (.conjRight pre)) rows neg
  exact .conjIntro (.conjLeft step) (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight step)))))

def redirectArrival {T : Program 3}
    (pre : Proof Δ (Service.Redirected.armed k init rest fallback scanner T a i table log labels shelf
      (Synthesis.request args certs f log shelf origin)))
    (ins : Proof Δ (Synthesis.inputs k init rest fallback a i table log labels w shelf args vals certs f)) :
    Proof Δ (arrival k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i w args certs f) := by
  let Z := Formula.eq (Annotation.left (note (selectedKey args certs f))) .zero
  have ready := Proof.conjLeft ins
  have rows := Proof.conjLeft ready
  have chk := Proof.conjLeft (Proof.conjRight ready)
  have neg := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have pos := Proof.conjRight (Proof.conjRight (Proof.conjRight ins))
  refine TreeScan.Orient.split Z ?_ ?_
  · have zero : Proof (Z :: Δ) Z := assumeEq
    have cmd : Proof (Z :: Δ) (.eq (Synthesis.request args certs f log shelf origin)
        (Term.ternary .ifZero .zero _ _)) :=
      mapThree .ifZero zero (.refl _) (.refl _)
    have h := Service.Redirected.runArmed (PRA.under Z pre) (PRA.under Z rows) (PRA.under Z chk)
      (PRA.under Z neg) (PRA.under Z pos) zero (cmd.eqTrans (zeroBranch _ _))
    have landed := Proof.conjLeft h
    exact .conjIntro (.conjLeft landed) (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight landed)))))
  · have nz : Proof (Z.neg :: Δ) Z.neg := .logical (.premise .zero)
    have arm := PRA.under Z.neg pre
    exact redirectNonzero arm (PRA.under Z.neg ins)
      ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))

def reachCall
    (pre : Proof Δ (Left.Register.armed k init rest fallback scanner a i table log labels shelf
      (Synthesis.request args certs f log shelf origin)))
    (ins : Proof Δ (Synthesis.inputs k init rest fallback a i table log labels w shelf args vals certs f)) :
    Proof Δ (arrival k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i w args certs f) := by
  apply Left.Register.resolve pre
  · intro P h
    exact directArrival h (PRA.under P ins)
  · intro P h
    exact redirectArrival h (PRA.under P ins)

end Queue
end Answer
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
