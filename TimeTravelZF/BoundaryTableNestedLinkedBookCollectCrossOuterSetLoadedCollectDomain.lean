import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectTransfer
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

open ProofTree.Context (branchEnv)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge)

def restoreDomain (step : Proof Δ (Selected.linked k policy g i z))
    (old : Proof Δ (domain k (Shelf.saved z) (Annotation.frame (note z)))) :
    Proof Δ (domain k (Batch.Mixed.now k policy g (.unary .succ i)).board
      (ProofTree.Context.resume (note z))) := by
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let t := note z
  let q := Shelf.trip (header g).budget z
  let u := Shelf.saved z
  let w := Annotation.frame t
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have tail := Proof.conjRight old
  have bounds₀ := Proof.conjRight tail
  have data := Proof.conjRight bounds₀
  have hi : Proof Δ (inBoard k u (pt w .one)) :=
    extendBound (fitOfGap (widthEq k u).symmEq) (Proof.conjLeft bounds₀)
  have edge := unpackEdge (k := k) (p := Term.zero) (b := Merge.output k u src.board q)
    (x := pt w .zero) (y := pt w .one)
    (Paste.keepEdge (Supply.archive k .zero) src.board q (.conjLeft data) hi (.conjRight data))
  have downEq := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode board))
  refine changeDomain (Proof.conjLeft (branchEnv (counter t) w)) ?_
  exact .conjIntro (fuelReturn step (.conjLeft old)) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjLeft bounds₀) (.conjIntro
      (replaceBound (mapOne (Machine.width k) board).symmEq (.refl _) (.conjLeft edge))
      ((mapTwo Lists.member downEq (.refl _)).eqTrans (.conjRight (.conjRight edge))))))

def graphAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  let t := note (selectedKey args certs f)
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame t x
  Formula.conj (submitted .graph k init rest fallback scanner a i table log labels tape w shelf args certs f origin)
    (.conj (domain k dst.board (ProofTree.Context.resume t))
    (.conj (Env.live (width k dst.board) (Env.obj v))
      (packedRows k init (Service.emitAt k rest) (Service.update k fallback) scanner a j table log labels tape v shelf
        (TreeScan.push (Exit.neg (form (rawQ 1 2 0))) .zero) (TreeScan.push (rhs x) .zero)
        (TreeScan.push (lhs c) .zero))))

def takeGraph
    (h : Proof Δ (awaiting .graph k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (graphAt k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have sub := submit .graph h
  have ret := Proof.conjLeft sub
  have landed := Proof.conjLeft ret
  have step := Proof.conjLeft landed
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have back := Proof.conjRight landed
  have zero := Proof.conjLeft (Proof.conjRight ret)
  have info := Proof.conjRight (Proof.conjRight sub)
  have mode := Proof.conjLeft (Proof.conjRight info)
  have guard₀ := Proof.impElim (useSaved (Proof.conjLeft info)) zero
  have saved := Proof.impElim (Proof.conjLeft (Proof.conjRight guard₀)) mode
  have live := liveAfter step (Proof.conjRight saved)
  have whole := Proof.conjRight (Proof.conjRight (Proof.conjRight info))
  have obj := projectWitness (Loaded.rename Higher.graphShape whole)
  have room := replaceBound (Prefix.Check.countEq (Supply.archive k dst.log) k dst.board) (.refl _) (Proof.conjLeft (Proof.conjLeft obj))
  exact .conjIntro sub (.conjIntro (restoreDomain step (.conjLeft saved))
    (.conjIntro (pushLive _ _ live room) (singletonAfter (.conjLeft h) pages
      (.conjLeft back) (.conjLeft (.conjRight back)) (.conjRight obj))))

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
