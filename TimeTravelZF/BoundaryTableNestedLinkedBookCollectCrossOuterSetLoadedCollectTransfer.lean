import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectProject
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

def transferTree
    (old : Proof Δ (packedRows k init (Service.emitAt k rest) (Service.update k fallback)
      scanner a i table log labels tape w shelf args vals certs))
    (h : Proof Δ (pending k init rest fallback scanner a i table log labels w shelf args certs f origin))
    (neg : Proof Δ (mem args (Exit.neg f)))
    (pos : Proof Δ (mem args f)) :
    let g := SourceBudget.input k a
    let N := (header g).budget
    let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
    let dst := Batch.Mixed.now k pol g (.unary .succ i)
    Proof Δ (Loaded.valid k N table dst.log dst.board log labels tape
      (Shelf.target args certs f) (Shelf.source (selectedKey args certs f))
      (valueAt k N args certs f) (Shelf.returnedTree k N args certs f)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  have landed := Proof.conjLeft h
  have link := Proof.conjLeft landed
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight landed))
  have matched := Proof.conjLeft (Proof.conjRight data)
  have safe := Proof.conjRight old
  have rows := Proof.conjRight (Proof.conjLeft old)
  have tests := Proof.conjRight (Proof.conjRight rows)
  have paid := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight safe)))
  have guards := Proof.conjRight (Proof.conjRight (Proof.conjRight paid))
  have both := deliveredChecks safe h pos
  have mobile := MobilePair.Bind.deliver (g := g) (policy := pol) (i := i) (.conjLeft rows)
    (.conjIntro (TreeCheck.select (.conjRight (.conjLeft tests)) pos)
      (Vault.select (.conjLeft guards) pos)) neg pos link matched
  have reply := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have restored := ArithmeticReturn.deliver (.conjLeft rows) (.conjRight tests) neg pos link matched
  have cert := SetReply.receive reply restored
  exact .conjIntro (.conjLeft cert) (.conjIntro (.conjRight cert) (.conjIntro (.conjRight mobile) both))

def awaiting (d₀ : Callback) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let run := Service.emitAt k rest
  let reply := Service.update k fallback
  let src := Batch.Mixed.now k (Block.policyAt k init run reply) g i
  let t := note (selectedKey args certs f)
  Formula.conj (packedRows k init run reply scanner a i table log labels tape w shelf args vals certs)
    (.conj (pagesAt k init rest fallback a i log)
    (.conj (Internal.lower src.grade .one)
    (.conj (mem args (Exit.neg f)) (.conj (mem args f)
    (.conj (.eq (Annotation.left t) .zero)
    (.conj (.eq (Service.mode t) (.numeral (d₀.index+1)))
      (.eq (Block.queued k init run reply g i) (waiting (Control.callState args certs f log shelf) origin))))))))

def submitted (d₀ : Callback) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let t := note z
  Formula.conj (pending k init rest fallback scanner a i table log labels w shelf args certs f origin)
    (.conj (pagesAt k init rest fallback a j log)
    (.conj (PageTest.atSaved (program k) N z)
    (.conj (.eq (Service.mode t) (.numeral (d₀.index+1)))
    (.conj (.eq (Command.pointer dst.board) .zero)
      (Loaded.valid k N table dst.log dst.board log labels tape (ProofTree.Context.resume t)
        (form d₀.source) (valueAt k N args certs f) (Shelf.returnedTree k N args certs f))))))

def submit (d₀ : Callback)
    (h : Proof Δ (awaiting d₀ k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (submitted d₀ k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  have old := Proof.conjLeft h
  have data := Proof.conjLeft old
  have rows := Proof.conjRight data
  have tail := Proof.conjRight rows
  have checks := Proof.conjRight tail
  have extra := Proof.conjRight h
  have pre := Proof.conjRight extra
  have neg := Proof.conjRight pre
  have pos := Proof.conjRight neg
  have zero := Proof.conjRight pos
  have mode := Proof.conjRight zero
  have ret := dispatchFrom (.conjLeft data) (.conjLeft tail) (.conjLeft pre)
    (.conjLeft rows) (.conjLeft checks) (.conjLeft neg) (.conjLeft pos) (.conjLeft zero) (.conjRight mode)
  have land := Proof.conjRight (Proof.conjLeft ret)
  have labels₀ := Proof.conjLeft (Proof.conjLeft land)
  have pages := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight labels₀)))
  have caller := Proof.conjLeft (Proof.conjRight (Proof.conjRight land))
  have routing := Proof.conjRight ret
  have allowed := largeRoute d₀.large (Proof.conjLeft mode) pages (.conjLeft caller)
    (.conjLeft routing) (.conjLeft (.conjRight routing))
  have kind := followMode d₀ (Proof.conjLeft mode) allowed
  have info := PageTest.afterTrip (Proof.conjLeft extra) data ret (Proof.conjLeft neg)
  have free := freeAfter (Nat.lt_trans (by decide : 1 < 5) d₀.large) (Proof.conjLeft rows)
    (Proof.conjLeft neg) (Proof.conjLeft mode) (Proof.conjLeft (Proof.conjLeft ret))
  have tree := transferTree old ret (Proof.conjLeft neg) (Proof.conjLeft pos)
  exact .conjIntro ret (.conjIntro (.conjRight info) (.conjIntro (.conjLeft info)
    (.conjIntro (.conjLeft mode) (.conjIntro free (Loaded.rename (.conjRight kind) tree)))))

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
