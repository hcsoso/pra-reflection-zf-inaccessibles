import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastFound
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

namespace Redirect
variable {T fallback : Program 3} {next args vals certs origin : Term n}

def tickets (k : Nat) := Block.tickets k (Service.emitAt k (.zero 3))
def updates (k : Nat) := Block.updatesAt (Service.update k (.zero 3))

def outputs (k : Nat) (init : Program 1) (rest fallback T : Program 3) (g i next : Term n) :=
  let emit := Service.emitAt k rest
  let decide := Service.update k fallback
  let pol := Block.policyAt k init emit decide
  let v := Batch.Mixed.reg k pol g
  Formula.conj (.eq (.ternary T i (v i) g) next)
    (.conj (.eq (Batch.Mixed.action k pol g i) (.ternary (tickets k) i (pair (v i) next) g))
      (.eq (Block.queued k init emit decide g (.unary .succ i))
        (.ternary (updates k) (pair i (v i)) (pair (v (.unary .succ i)) next) g)))

def change (ok : Proof Δ (outputs k init rest fallback T g i next))
    (e : Proof Δ (.eq next x)) : Proof Δ (outputs k init rest fallback T g i x) :=
  .conjIntro ((Proof.conjLeft ok).eqTrans e) (.conjIntro
    ((Proof.conjLeft (Proof.conjRight ok)).eqTrans
      (mapThree (tickets k) (.refl _) (mapTwo .pairCode (.refl _) e) (.refl _)))
    ((Proof.conjRight (Proof.conjRight ok)).eqTrans
      (mapThree (updates k) (.refl _) (mapTwo .pairCode (.refl _) e) (.refl _))))

def issueVia (T cmd : Program 3) : Program 3 :=
  cmd.apply₃ (.proj 0) (Program.pairCode.apply₂ (.proj 1) T) (.proj 2)

def call {cmd : Program 3}
    (ok : Proof Δ (outputs k init rest fallback T g i next))
    (ticket : let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
              let v := Batch.Mixed.reg k pol g i
              Proof Δ (.eq (.ternary (tickets k) i (pair v next) g)
                (.ternary (Controller.liftCommand k cmd) i (pair v next) g)))
    (arg : let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
           let v := Batch.Mixed.reg k pol g i
           Proof Δ (.eq (.ternary cmd i (pair v next) g)
             (Command.askTrip (keyDot t) (markDot t) (markDot t) (Annotation.origin t) .one))) :
    let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
    Proof Δ (.conj (Batch.Mixed.atCall k pol (issueVia T cmd) g i)
      (.eq (.ternary (issueVia T cmd) i (Batch.Mixed.reg k pol g i) g)
        (Command.askTrip (keyDot t) (markDot t) (markDot t) (Annotation.origin t) .one))) := by
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let v := Batch.Mixed.reg k pol g i
  let ys := Generate.triple i v g
  have d : Proof Δ (.eq (.ternary (issueVia T cmd) i v g) (.ternary cmd i (pair v next) g)) :=
    ternaryComp cmd (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
      (binaryComp .pairCode (.proj 1) T ys (.equation (.proj 1 ys)) (.conjLeft ok))
      (.equation (.proj 2 ys))
  have out := binaryComp (Command.expandCode k) (.proj 1) (issueVia T cmd) ys
    (.equation (.proj 1 ys)) d
  exact .conjIntro ((Proof.conjLeft (Proof.conjRight ok)).eqTrans (ticket.eqTrans
    ((Controller.liftEq _ _ _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) out.symmEq)))))
    (d.eqTrans arg)

def arrive {cmd : Program 3}
    (ok : Proof Δ (outputs k init rest fallback T g i next))
    (ticket : let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
              let v := Batch.Mixed.reg k pol g i
              Proof Δ (.eq (.ternary (tickets k) i (pair v next) g)
                (.ternary (Controller.liftCommand k cmd) i (pair v next) g)))
    (arg : let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
           let v := Batch.Mixed.reg k pol g i
           let t := note (selectedKey ctx cs f)
           Proof Δ (.eq (.ternary cmd i (pair v next) g)
             (Command.askTrip (keyDot t) (markDot t) (markDot t) (Annotation.origin t) .one)))
    (passed : Proof Δ (Inputs.passes (Batch.Mixed.check k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))) i g))
    (active : Proof Δ (Batch.Mixed.active k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i))
    (grade : Proof Δ (Internal.lower (Batch.Mixed.now k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i).grade .one))
    (rows : let r := Batch.Mixed.now k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i
            Proof Δ (Shelf.valid k (header g).budget table r.log r.board log (size log) w ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) :
    Proof Δ (.conj (Batch.Mixed.atCall k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) (issueVia T cmd) g i)
      (Selected.linked k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i (selectedKey ctx cs f))) := by
  have entry := Shelf.select rows deny
  have detail := Nested.denial (Proof.conjLeft entry)
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight detail))
  have credit := Nested.surplus (Proof.conjLeft entry)
  have h := call (t := note (selectedKey ctx cs f)) ok ticket arg
  refine .conjIntro (.conjLeft h) ?_
  exact Batch.Mixed.Linked.linkedReturn (.conjIntro passed (.conjIntro active
    (.conjIntro grade (.conjLeft (.conjRight page))))) (.conjLeft h) (.conjRight h)
    (extendBound credit (incBound (incBound (fitOfGap (zeroAdd _)))))

end Redirect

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
