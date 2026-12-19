import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPinRestart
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

namespace Pin
open Service.Regular
open Service.Regular.Refill
open Path.Retain
def restoreAt
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (done : Proof Δ (Selected.linked k (policyAt k init rest fallback) (SourceBudget.input k a) i
      (selectedKey args certs f))) :
    Proof Δ (Vault.restoredTail k (policyAt k init rest fallback)
      a i labels tape log shelf args certs f) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let z := selectedKey args certs f
  have packed := Proof.conjLeft old
  have data := Proof.conjLeft packed
  have guards := Proof.conjRight packed
  have tests := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight guards)))
  have cells := Proof.conjLeft (Proof.conjRight (Proof.conjRight tests))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight done))
  have records := Proof.conjLeft data
  have cur := Proof.conjLeft records
  have active := Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur))
  have sync := Proof.conjRight (Proof.conjRight cur)
  have len := (Proof.conjLeft sync).eqTrans (mapOne Lists.size pages).symmEq
  have store := Proof.conjRight (Proof.conjRight records)
  have book := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have ids := Proof.conjRight (Proof.conjRight active)
  have extend : ∀ {A : Formula n} {j x : Term n},
      Proof (A :: Δ) (Travel.slot src.log j x) → Proof (A :: Δ) (Travel.slot dst.log j x) :=
    fun h => (mapTwo Lists.lookup (PRA.under _ pages) (.refl _)).eqTrans h
  have more := Vault.grow (P := dst.log) (L := labels) (H := tape) extend (fun h => h)
    (Proof.conjLeft sync) ids store book (fun h => h) (withinSelf _) cells
  have kept := Book.grow (P := dst.log) (L := labels) extend (fun h => h) (Proof.conjLeft sync) ids store book
  have rows := Proof.conjLeft (Proof.conjRight data)
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have raw := Proof.conjRight (Shelf.fromContext rows deny)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft raw)))
  have slot := Proof.conjLeft (Proof.conjRight hit)
  have tail := Store.lookup (z := z) (Store.relocate pages store) slot
  have id := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft done))))
  have rest₀ := Vault.thawAt raw done hit tail len id (Book.lookup kept slot) (Scan.lookup more slot)
  exact .conjIntro more rest₀

def restoreHere
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (h : Proof Δ (arrived k init rest fallback scanner a i table log labels tape w shelf args certs f origin)) :
    Proof Δ (Vault.restoredTail k (policyAt k init rest fallback)
      a i labels tape log shelf args certs f) :=
  restoreAt old (.conjLeft (.conjLeft (.conjLeft h)))

def recoverHere
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (h : Proof Δ (arrived k init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f)))))
    (mem : let g := SourceBudget.input k a
           let r := Batch.Mixed.now k (policyAt k init rest fallback) g (.unary .succ i)
           Proof Δ (Service.Regular.membership labels (snapshot k r.log r.board)
             (candidate k g args certs f) (Seal.Regular.Gate.firstRep (Annotation.frame (note (selectedKey args certs f))))
             (Service.Regular.Refill.payload k g args certs f)))
    (pages : let r := Batch.Mixed.now k (policyAt k init rest fallback)
               (SourceBudget.input k a) (.unary .succ i)
             Proof Δ (.eq dst.log r.log))
    (board : let g := SourceBudget.input k a
             let r := Batch.Mixed.now k (policyAt k init rest fallback) g (.unary .succ i)
             Proof Δ (.eq dst.board (Frame.refilled (header g).budget r.board (candidate k g args certs f)))) :
    let g := SourceBudget.input k a
    let z := selectedKey args certs f
    let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
    let y := candidate k g args certs f
    let d := Env.get (savedXs z) .zero
    let c := Env.get (savedTrees shelf z) .zero
    let m := Service.Regular.Refill.payload k g args certs f
    Proof Δ (Vault.checked k labels tape (snapshot k dst.log dst.board) (Seal.Regular.frame X y)
      Seal.Regular.depsCtx (Seal.Regular.stash d m) (Service.Regular.Refill.pairTrees X y d c m)) := by
  let g := SourceBudget.input k a
  let N := (header g).budget
  let r := Batch.Mixed.now k (policyAt k init rest fallback) g (.unary .succ i)
  let y := candidate k g args certs f
  let z := selectedKey args certs f
  let t := note z
  have tail := restoreHere old h
  have neg := Vault.Refill.point (z := z) (shelf := shelf) reg (.conjRight tail)
  have item := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have head := Proof.conjLeft (Proof.conjRight (Proof.conjRight item))
  have eq := (Proof.conjLeft reg).eqTrans Seal.Regular.questionEq
  have reps := Proof.conjLeft (Env.unpack (Proof.conjLeft (Proof.conjRight reg)))
  have frame := (Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter t) (Annotation.frame t))).eqTrans reps
  have lit := Vault.Refill.extract (Parametric.relabel (.refl _) eq (.refl _) (.conjLeft item)) head frame
  have pos := Proof.conjLeft (Proof.conjRight (Proof.conjLeft mem))
  have cur := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old)))
  have link := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft h))
  have pass := Proof.conjLeft link
  have ids := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have len := (Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))).eqTrans
    (mapOne Lists.size (Proof.conjLeft (Proof.conjRight (Proof.conjRight link)))).symmEq
  have sync := syncSaved len (Clocked.reached pass) (Proof.conjLeft ids)
  have next := Vault.Refill.keep (s := snapshot k r.log r.board) (t := snapshot k r.log (Frame.refilled N r.board y))
    (L := labels) (H := tape) (fun h => Service.Regular.Refill.keepDot N y h) (Service.Regular.Refill.directed k N r.log r.board y)
    (fun h => h) (fun h => h) (withinSelf _) sync pos lit
  exact Scan.retag (Paste.viewEq k pages board) (.refl _) (.refl _) (.refl _) (.refl _)
    (Vault.Refill.prepareRows (Env.get (savedXs z) .zero) neg next)
end Pin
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
