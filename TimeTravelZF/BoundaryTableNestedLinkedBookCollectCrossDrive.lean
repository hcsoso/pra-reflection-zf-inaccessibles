import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossSchedule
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
namespace Driver
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def policyFor (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  Left.policyAt k init (dispatch k) (tailAt k rest) (response k) fallback

def drive
    (call : Proof Δ (Call.activeCall k init (dispatch k) (tailAt k rest) (response k) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (five : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 5))) :
    Proof Δ (Cross.route k (policyFor k init rest fallback) (SourceBudget.input k a)
      (.unary .succ i) (selectedFrame (selectedKey args certs f)) .one) := by
  let g := SourceBudget.input k a
  let pol := policyFor k init rest fallback
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let v := Batch.Mixed.reg k pol g j
  let u := Batch.Mixed.reg k pol g m
  have ins := Proof.conjLeft call
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight call))
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft data) zero)
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight pending)))
  have tag := (modeEq v args certs f log shelf origin).eqTrans five
  have forward := Service.Regular.bypass (d := 3) (other := Call.minEmit k (dispatch k))
    (alternate := Call.minReply k (response k))
    (rest := Service.Regular.Refill.roof (Call.Layout.ticket (tailAt k rest)))
    (fallback := Service.Regular.Refill.decider k (Call.Layout.continuation k fallback))
    ins pending ((mapOne modeCode q).eqTrans tag)
  have actions := Proof.conjRight (Proof.conjRight forward)
  have first := (Proof.conjLeft actions).eqTrans (send k j v g tag)
  have next := (Proof.conjRight actions).eqTrans (reply k j v u g tag)
  have step := Proof.conjLeft (Controller.output next)
  exact .conjIntro first (step.eqTrans ((command k rest m u g v _).eqTrans
    (emitEq k m u g v args certs f log shelf origin)))

def completed (k : Nat) (pol : Program 3) (a i z : Term n) :=
  Formula.conj (Check.ready k pol a i z)
    (result k pol (SourceBudget.input k a) (.unary .succ i) (selectedFrame z) .one)

def run
    (call : Proof Δ (Call.activeCall k init (dispatch k) (tailAt k rest) (response k) fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (five : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 5)))
    (checkedRows : Proof Δ (Check.current k (policyFor k init rest fallback) a i w args vals certs)) :
    Proof Δ (completed k (policyFor k init rest fallback) a i (selectedKey args certs f)) := by
  have h := Check.authorize call zero five checkedRows
  exact .conjIntro h (afterLink (.conjLeft h) (.conjLeft (.conjRight h)) (drive call zero five))

def runLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let pol := policyFor k init rest fallback
  let z := selectedKey args certs f
  Formula.imp (Call.activeCall k init (dispatch k) (tailAt k rest) (response k) fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note z)) .zero)
    (.imp (.eq (Service.mode (note z)) (.numeral 5))
    (.imp (Check.current k pol a i w args vals certs) (completed k pol a i z))))

def runInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (runLaw k init rest fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact run (init := init) (rest := rest) (fallback := fallback) (scanner := scanner)
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Driver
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
