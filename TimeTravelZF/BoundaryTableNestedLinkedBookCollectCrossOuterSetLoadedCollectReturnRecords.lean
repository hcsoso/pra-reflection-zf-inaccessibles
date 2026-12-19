import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnBoth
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

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)

def keepRecords {emit decide : Program 3}
    (old : Proof Δ (records (combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init emit decide a i labels log shelf))
    (pass : Proof Δ (Inputs.passes (Batch.Mixed.check k (Block.policyAt k init emit decide))
      (.unary .succ i) (SourceBudget.input k a)))
    (cmd : Proof Δ (.eq (Batch.Mixed.action k (Block.policyAt k init emit decide) (SourceBudget.input k a) i)
      (Batch.Mixed.original x)))
    (pages : let g := SourceBudget.input k a
             let pol := Block.policyAt k init emit decide
             Proof Δ (.eq (Batch.Mixed.now k pol g (.unary .succ i)).log (Batch.Mixed.now k pol g i).log)) :
    Proof Δ (.conj (records (combined k) k init (Block.tickets k emit) (Block.updatesAt decide) scanner
      a (.unary .succ i) table log shelf labels)
      (Book.current k init emit decide a (.unary .succ i) labels log shelf)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init emit decide
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have cur := Proof.conjLeft old
  have active := Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur))
  have clk := Proof.conjRight cur
  have sync := Proof.conjRight clk
  have len := (Proof.conjLeft sync).eqTrans (mapOne Lists.size pages).symmEq
  have tape := (Labels.advancePlain (Proof.conjLeft clk) cmd).eqTrans
    (Labels.fixed _ (mapOne Lists.size pages))
  have safe := Permit.rebase dst.board pages (Proof.conjRight sync)
  have store := Proof.conjRight old
  have reg : Proof Δ (Records.holds k scanner a table dst.log log shelf) :=
    .conjIntro (.conjLeft store) (Store.relocate pages (.conjRight store))
  have book : Proof Δ (Book.holds k labels dst.log log shelf) := by
    refine Book.grow ?_ (fun h => h) (.conjLeft sync) (.conjRight (.conjRight active))
      (.conjRight store) prior
    intro A j u slot
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans slot
  exact .conjIntro (.conjIntro (.conjIntro pass (.conjIntro tape (.conjIntro len safe))) reg) book


def context : Term n := Service.Least.two (form (rawAnswer 0 1 2)) negative

def certsAt (k : Nat) (N p b w x c : Term n) :=
  Service.Least.two (positive k b w x c).cert (refutation k N p b w (pointX x) (failCert c)).cert

def valuesAt (k : Nat) (N p b w x c : Term n) :=
  Service.Least.two (positive k b w x c).value (refutation k N p b w (pointX x) (failCert c)).value

def guarded (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k pol g m
  let v := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let y := recipient k src.board v (pointX x)
  let j := Ordinary.bump 2 m
  Formula.conj (packedRows k init (Service.emitAt k rest) (Service.update k fallback) scanner
    a j table log (snoc labels .zero) (snoc tape .zero) y shelf context
    (valuesAt k N src.log src.board v x c) (certsAt k N src.log src.board v x c))
    (pagesAt k init rest fallback a j log)

def protect (j : Nat)
    (h : Proof Δ (paired (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (cmd : Proof Δ (instructions (j+1) init rest fallback a i args certs f)) :
    Proof Δ (guarded (j+1) init rest fallback scanner a i table log labels tape shelf args certs f) := by
  let k := j+1
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k pol g m
  have trip := Proof.conjLeft h
  have start := Proof.conjLeft trip
  have data := Proof.conjRight start
  have old := Proof.conjRight (Proof.conjRight data)
  have pass := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old)))
  have fuel := Proof.conjLeft (Proof.conjLeft data)
  have zero : Proof Δ (slotBound k .zero) := Raise.numeralLe 1 k (by omega)
  have first := Permit.carry old zero (.conjLeft cmd) (positiveOf fuel)
  have mid := Proof.conjRight first
  have midRows := Proof.conjLeft mid
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft first)))
  have done := Proof.conjLeft (Proof.conjRight trip)
  have last := Proof.conjLeft (Proof.conjRight (Proof.conjRight done))
  have eq := last.eqTrans pages.symmEq
  have saved := keepRecords (emit := Service.emitAt k rest) (decide := Service.update k fallback)
    (i := .unary .succ m) (.conjLeft midRows) (.conjLeft (.conjRight (.conjRight midRows)))
    (.conjLeft done) (.conjRight cmd) eq
  have proofs := Proof.conjRight h
  have no := singletonAfter mid eq (.conjLeft saved) (.conjRight saved) (.conjRight proofs)
  have store := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft old)))
  have audit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft start))
  exact .conjIntro (augment no (.conjLeft proofs))
    (PageTest.keepPages last (PageTest.singleDraw (debit src.board) store audit))

end CounterReturn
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
