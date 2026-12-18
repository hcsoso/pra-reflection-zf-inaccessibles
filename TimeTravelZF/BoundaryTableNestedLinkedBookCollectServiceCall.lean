import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReenter
import TimeTravelZF.BoundaryTableNestedServiceControl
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

namespace Service

def emitAt (k : Nat) (rest : Program 3) :=
  Returning.emitAt k (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)

def driverAt (k : Nat) (init : Program 1) (rest decide : Program 3) :=
  (Schedule.Transfer.issue k).apply₃ (.proj 0 : Program 3)
    ((Controller.program k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide)).apply₂
      (.proj 0) (.proj 2)) (.proj 2)

def emitEq (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.tickets k (emitAt k rest)) i (pair v (tagged 8 x)) g)
      (.ternary (Controller.liftCommand k (Schedule.Transfer.issue k)) i (pair v (tagged 8 x)) g)) :=
  (Dispatch.skip (j := 8) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 8) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    (hit 8 _ _ _ _ _ _))))))))

def readCmd (q : Proof Δ (.eq (Block.queued k init (emitAt k rest) decide g i) x)) :
    let v := Batch.Mixed.reg k (Block.policyAt k init (emitAt k rest) decide) g i
    Proof Δ (.eq (.ternary (driverAt k init rest decide) i v g)
      (.ternary (Schedule.Transfer.issue k) i (pair v x) g)) := by
  let ys := Generate.triple i (Batch.Mixed.reg k (Block.policyAt k init (emitAt k rest) decide) g i) g
  have e := Controller.sync (Δ := Δ) k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide) g i
  exact ternaryComp (Schedule.Transfer.issue k) (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    ((binaryComp (Controller.program k init (Block.tickets k (emitAt k rest)) (Block.updatesAt decide))
      (.proj 0) (.proj 2) ys (.equation (.proj 0 ys)) (.equation (.proj 2 ys))).eqTrans
        (e.eqTrans (mapTwo .pairCode (.refl _) q))) (.equation (.proj 2 ys))

def commands (q : Proof Δ (.eq (Block.queued k init (emitAt k rest) decide g i)
    (waiting (Control.callState ctx cs f log shelf) x))) :
    let pol := Block.policyAt k init (emitAt k rest) decide
    let d := driverAt k init rest decide
    let v := Batch.Mixed.reg k pol g i
    let t := note (selectedKey ctx cs f)
    Proof Δ (.conj (Batch.Mixed.atCall k pol d g i)
      (.eq (.ternary d i v g) (Command.askTrip (keyDot t) (markDot t) (markDot t) (Annotation.origin t) .one))) := by
  let pol := Block.policyAt k init (emitAt k rest) decide
  let v := Batch.Mixed.reg k pol g i
  let ys := Generate.triple i v g
  have call := readCmd q
  have arg := call.eqTrans (Schedule.Transfer.issueEq k i v g ctx cs f log shelf x)
  have out := binaryComp (Command.expandCode k) (.proj 1) (driverAt k init rest decide) ys
    (.equation (.proj 1 ys)) call
  have cmd := (Proof.conjLeft (Controller.output q)).eqTrans ((emitEq _ _ _ _ _ _).eqTrans
    ((Controller.liftEq _ _ _ _ _ _).eqTrans
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) out.symmEq))))
  exact .conjIntro cmd (arg.eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (Carrier.valueEq true) (.refl _))))

def land (q : Proof Δ (.eq (Block.queued k init (emitAt k rest) decide g i)
      (waiting (Control.callState ctx cs f log shelf) x)))
    (passed : Proof Δ (Inputs.passes (Batch.Mixed.check k (Block.policyAt k init (emitAt k rest) decide)) i g))
    (active : Proof Δ (Batch.Mixed.active k (Block.policyAt k init (emitAt k rest) decide) g i))
    (grade : Proof Δ (Internal.lower (Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) decide) g i).grade .one))
    (rows : let r := Batch.Mixed.now k (Block.policyAt k init (emitAt k rest) decide) g i
            Proof Δ (Shelf.valid k (header g).budget table r.log r.board log (size log) w ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) :
    Proof Δ (Selected.linked k (Block.policyAt k init (emitAt k rest) decide) g i (selectedKey ctx cs f)) := by
  have ticket := Shelf.select rows deny
  have detail := Nested.denial (Proof.conjLeft ticket)
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight detail))
  have credit := Nested.surplus (Proof.conjLeft ticket)
  have cmd := commands q
  exact Batch.Mixed.Linked.linkedReturn (.conjIntro passed (.conjIntro active
    (.conjIntro grade (.conjLeft (.conjRight page))))) (.conjLeft cmd) (.conjRight cmd)
    (extendBound credit (incBound (incBound (fitOfGap (zeroAdd _)))))

end Service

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
