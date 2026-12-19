import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnRows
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


def graphFrame (w x y : Term n) := Env.extended false (Env.extended false w x) y

def graphMatch (k : Nat) (N p b w x y : Term n) :=
  let A₀ := form (graph 1 0 3)
  Path.Retain.PhysicalReturn.matchAt (finalState k N p b w)
    (graphFrame w x y) (Env.extended false (recipient k b w x) y) A₀ A₀

def alignGraph (p : Term n) (old : Proof Δ (reserve k N b w))
    (hx : Proof Δ (inBoard k b x)) (hy : Proof Δ (inBoard k b y)) :
    Proof Δ (graphMatch k N p b w x y) := by
  let ps := params w
  let q := rep w
  let j := Merge.image k (debit b) q
  let v := recipient k b w x
  let src := graphFrame w x y
  let dst := Env.extended false v y
  have first := Env.extendEq (Δ := Δ) false w x
  have second := Env.extendEq (Δ := Δ) false (Env.extended false w x) y
  have last := Env.extendEq (Δ := Δ) false v y
  have out := Env.unpack (Proof.refl (Δ := Δ) v)
  have prev := (Proof.conjLeft first).eqTrans (mapTwo .nodeCode (.refl _) (unpackFrame old))
  have left := (Proof.conjLeft second).eqTrans (mapTwo .nodeCode (.refl _) prev)
  have right := (Proof.conjLeft last).eqTrans (mapTwo .nodeCode (.refl _) (Proof.conjLeft out))
  have slot₀ := hasParameter old
  have binding := changeRoof src dst left right slot₀
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight (pairData old)))
  have rows := diagonalRows p old (liveParams old)
  have all := Rows.prepend y (Rows.prepend x (Rows.prepend q rows
    (selfAt N p w (Paste.boundOf hit))) (selfAt N p w hx)) (selfAt N p w hy)
  have len := (sizeCons (Δ := Δ) y (TreeScan.push x (TreeScan.push q ps))).eqTrans
    (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ (sizeCons _ _))))
  have cmp := compareRows (o := 4) (graph 1 0 3) (by decide)
    (replaceBound len.symmEq (.refl _) (incBound (incBound (incBound slot₀)))) all
  have base := ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight left cmp)
  have walk := moveGraph binding (ObjectWalk.Reverse.resetRight left base)
  have nums := (Proof.conjRight second).eqTrans (Proof.conjRight first)
  have same := nums.eqTrans ((Proof.conjRight last).eqTrans (Proof.conjRight out)).symmEq
  exact .conjIntro (.conjLeft (Paste.physical k (Supply.archive k (savedPage p (debit b))) (debit b)
    (Return.now k N p (debit b)) (travelData k N p b w)))
    (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro (Cert.Vault.Frozen.codeEq same (.refl _)) walk))

def denialMatch (k : Nat) (N p b w x : Term n) :=
  let f := Exit.neg (form (rawAnswer 0 1 2))
  Path.Retain.PhysicalReturn.matchAt (finalState k N p b w)
    (Nested.Right.moved k (debit b) (Env.extended false w x)) (recipient k b w x) f f

def alignDenial (old : Proof Δ (reserve k N b w))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k p b)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) x (pt w (.numeral 2)))) :
    Proof Δ (denialMatch k N p b w x) := by
  let ps := params w
  let U := debit b
  let j := Merge.image k U (rep w)
  let ar := Supply.archive k (savedPage p U)
  have rows := parameters p old (liveParams old)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight (pairData old)))
  have roof := rightSelf N p w (Paste.boundOf hit)
  have hx := Batch.chargedLive (Proof.conjLeft (unpackEdge edge))
  have arg := OrdinaryCall.joinedAgreement ar hx (Merge.stillPresent N p hx) (agreeInput old closed edge)
  have all := Rows.prepend x (Rows.prepend j rows roof) arg
  have len := (sizeCons (Δ := Δ) x (TreeScan.push j ps)).eqTrans (mapOne .succ (sizeCons _ _))
  have cmp := compareRows (o := 3) (rawAnswer 0 1 2) (by decide)
    (replaceBound len.symmEq (.refl _) (incBound (incBound (hasParameter old)))) all
  have out := Env.unpack (Proof.refl (Δ := Δ) (recipient k b w x))
  have first := Env.extendEq (Δ := Δ) false w x
  have move := Nested.Right.projections (Δ := Δ) k U (Env.extended false w x)
  have prev := (Proof.conjLeft first).eqTrans (mapTwo .nodeCode (.refl _) (unpackFrame old))
  have tail := mappedCons (Δ := Δ) (Machine.Trip.shift k) (rep w) ps (Merge.count U)
  have shifted := (mappedCons (Δ := Δ) (Machine.Trip.shift k) x (TreeScan.push (rep w) ps) (Merge.count U)).eqTrans
    (mapTwo .nodeCode (.refl _) tail)
  have obj := (Proof.conjLeft move).eqTrans ((mapTwo (Machine.Trip.slots k) prev (.refl _)).eqTrans shifted)
  have link := ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight obj cmp)
  have walk := ObjectWalk.Reverse.resetRight (Proof.conjLeft out) link
  have same := (Proof.conjRight move).eqTrans ((Proof.conjRight first).eqTrans (Proof.conjRight out).symmEq)
  exact .conjIntro (.conjLeft (Paste.physical k ar U (Return.now k N p U) (travelData k N p b w)))
    (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro (Cert.Vault.Frozen.codeEq same (.refl _))
      (ObjectWalk.Reverse.negate walk)))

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
