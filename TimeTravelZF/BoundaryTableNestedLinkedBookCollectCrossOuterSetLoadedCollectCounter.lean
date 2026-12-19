import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectDomain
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge)
open ProofTree.Context (branchEnv)

def restorePair (eq : Proof Δ (.eq B (Merge.output k u b d)))
    (old : Proof Δ (reservePair k N u x j r q h)) :
    Proof Δ (reservePair k N B x j r q h) := by
  have tail := Proof.conjRight old
  have more := Proof.conjRight tail
  have rows := Proof.conjRight more
  have page := eq.eqTrans (Merge.restoreEq k b d (PairRange.allPairs (controls u)).symmEq)
  have marks := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode page))
  have edge := unpackEdge (k := k) (p := Term.zero) (b := Merge.output k u b d)
    (x := x) (y := r) (Paste.keepEdge (Supply.archive k .zero) b d (.conjLeft old)
      (Paste.boundOf (.conjLeft tail)) (.conjRight rows))
  have downEq := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))
  exact .conjIntro (replaceBound (mapOne (Machine.width k) eq).symmEq (.refl _) (.conjLeft edge))
    (.conjIntro (Pages.onBoard page (Merge.keepDot _ _ _ _ (.conjLeft tail)))
      (.conjIntro (Pages.onBoard page (Merge.keepDot _ _ _ _ (.conjLeft more)))
        (.conjIntro (changeMem marks (Merge.keepMark k _ _ _ _ (.conjLeft rows)))
          (changeMem downEq (.conjRight (.conjRight edge))))))

def restoreReserve (step : Proof Δ (Selected.linked k policy g i z))
    (old : Proof Δ (reserve k N (Shelf.saved z) (Annotation.frame (note z)))) :
    Proof Δ (reserve k N (Batch.Mixed.now k policy g (.unary .succ i)).board
      (ProofTree.Context.resume (note z))) := by
  let t := note z
  let w := Annotation.frame t
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have tail := Proof.conjRight old
  have more := Proof.conjRight tail
  have keys := Proof.conjRight more
  have data := Proof.conjRight keys
  refine changeReserve (Proof.conjLeft (branchEnv (counter t) w)) ?_
  exact makeReserve (fuelReturn step (.conjLeft old)) (.conjLeft tail) (.conjLeft more)
    (.refl _) (.refl _) (.refl _) (.conjLeft keys) (.conjLeft data) (restorePair board (.conjRight data))

def counterAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  let t := note (selectedKey args certs f)
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := ProofTree.Context.resume t
  Formula.conj (submitted .counter k init rest fallback scanner a i table log labels tape w shelf args certs f origin)
    (.conj (reserve k N dst.board v)
    (.conj (projected k N table dst.log dst.board log labels tape v x c)
      (packedRows k init (Service.emitAt k rest) (Service.update k fallback) scanner a j table log labels tape
        (Env.extended false v (pointX x)) shelf (TreeScan.push (Exit.neg (form (rawAnswer 0 1 2))) .zero)
        (TreeScan.push (failValue x) .zero) (TreeScan.push (failCert c) .zero))))

def takeCounter
    (h : Proof Δ (awaiting .counter k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (counterAt k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  have sub := submit .counter h
  have ret := Proof.conjLeft sub
  have landed := Proof.conjLeft ret
  have step := Proof.conjLeft landed
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have back := Proof.conjRight landed
  have zero := Proof.conjLeft (Proof.conjRight ret)
  have info := Proof.conjRight (Proof.conjRight sub)
  have mode := Proof.conjLeft (Proof.conjRight info)
  have saved := pairFrom (Proof.conjLeft info) zero mode
  have whole := Proof.conjRight (Proof.conjRight (Proof.conjRight info))
  have parts := projectCounter whole
  exact .conjIntro sub (.conjIntro (restoreReserve step saved)
    (.conjIntro parts (singletonAfter (.conjLeft h) pages
      (.conjLeft back) (.conjLeft (.conjRight back)) (.conjRight (.conjRight parts)))))

def takeGraphInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (awaiting .graph k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (graphAt k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (takeGraph (vals := .var 3) (.logical (.premise .zero)))

def takeCounterInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (awaiting .counter k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (counterAt k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (takeCounter (vals := .var 3) (.logical (.premise .zero)))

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
