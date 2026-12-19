import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnCompare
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

def travelData (k : Nat) (N p b w : Term n) :=
  let r := prior w
  let a := keyRecord k N b w
  Travel.fields a (Return.marker k N p (debit b)) a r (rep w)

def finalState (k : Nat) (N p b w : Term n) :=
  snapshot k (savedPage p (debit b)) (joined k N p b w)

def selfAt (N p w : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Travel.Agreement.agrees (finalState k N p b w) x x) := by
  let u := debit b
  let q := travelData k N p b w
  let ar := Supply.archive k (savedPage p u)
  let B := Return.now k N p u
  exact Paste.diagonal k ar u B q
    (replaceBound (Paste.sizeEq k ar u B q).symmEq (.refl _) (Merge.leftBound B q (Batch.chargedLive hx)))

def diagonalRows (p : Term n) (old : Proof Δ (reserve k N b w))
    (live : Proof Δ (Env.live (prior w) h)) :
    Proof Δ (Rows.done (finalState k N p b w) h h h) := by
  have data := pairData old
  have bound := withinPrev (Paste.boundOf (Proof.conjLeft (Proof.conjRight data)))
  have early : Proof Δ (Env.live (width k b) h) := Env.enlarge live bound
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  let s := finalState k N p b w
  let i := Inputs.witness (Inputs.inspect (Rows.test false)) (size h)
    (Inputs.bundle (Rows.positions s .zero .zero .zero) h h h)
  let P := Inputs.inRange h i
  exact Rows.encode (selfAt N p w (Env.everyIndex (PRA.under P early) i))

def parameterAt (p : Term n) (old : Proof Δ (reserve k N b w))
    (lt : Proof Δ (Internal.lower (prior w) (.unary .succ f))) :
    Proof Δ (Travel.Agreement.agrees (finalState k N p b w) f (Merge.image k (debit b) f)) := by
  have hit := Proof.conjLeft (Proof.conjRight (LocalPair.pay (pairData old)))
  have hx := extendBound (withinPrev (Paste.boundOf hit)) lt
  exact OrdinaryCall.joinedAgreement (Supply.archive k (savedPage p (debit b))) hx
    (Merge.stillPresent N p hx) (agreeParameter p old lt)

def parameters (p : Term n) (old : Proof Δ (reserve k N b w))
    (early : Proof Δ (Env.live (prior w) xs)) :
    Proof Δ (Rows.done (finalState k N p b w) xs xs (Merge.translated k (debit b) xs)) := by
  refine Inputs.build (.refl _) (View.mappedSize _ _ _) (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _)
    (Inputs.value (Merge.savedSlot k (debit b) (Inputs.available assumeEq))).symmEq
    (Rows.encode (parameterAt p (PRA.under _ old) (Env.everyIndex (PRA.under _ early) _)))

def rightSelf (N p w : Term n) (hx : Proof Δ (inBoard k b x)) :
    let j := Merge.image k (debit b) x
    Proof Δ (Travel.Agreement.agrees (finalState k N p b w) j j) := by
  let u := debit b
  let q := travelData k N p b w
  let ar := Supply.archive k (savedPage p u)
  let B := Return.now k N p u
  exact Paste.diagonal k ar u B q
    (replaceBound (Paste.sizeEq k ar u B q).symmEq (.refl _)
      (Merge.rightBound u q (Merge.stillPresent N p (Batch.chargedLive hx))))


def params (w : Term n) := tl (Env.obj w)
def recipient (k : Nat) (b w x : Term n) :=
  Env.packed .zero .zero .zero (pair
    (TreeScan.push x (TreeScan.push (Merge.image k (debit b) (rep w)) (params w))) (Env.nums w))

def unpackFrame (old : Proof Δ (reserve k N b w)) :
    Proof Δ (.eq (Env.obj w) (TreeScan.push (rep w) (params w))) := by
  have pos := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have head := Depth.Row.headSlot (Δ := Δ) (Env.obj w)
  have ne : Proof Δ (Formula.eq (Env.obj w) .zero).neg := by
    apply Proof.impIntro
    have eq := (mapOne .leftCode ((mapOne .pred
      (show Proof (Formula.eq (Env.obj w) .zero :: Δ) (.eq (Env.obj w) .zero) from assumeEq)).eqTrans predZero)).eqTrans Internal.leftZero
    exact .impElim (.succNotZero _) ((PRA.under _ (pos.symmEq.eqTrans head)).eqTrans eq)
  exact (PairRange.nonempty ne).symmEq.eqTrans (mapTwo .nodeCode head.symmEq (.refl _))

def hasParameter (old : Proof Δ (reserve k N b w)) :
    Proof Δ (Inputs.inRange (params w) .zero) := by
  have len := (mapOne Lists.size (unpackFrame old)).eqTrans (sizeCons _ _)
  have cap := Inst.strip (replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight old)))
  exact withinPrev (withinPrev cap)

def liveParams (old : Proof Δ (reserve k N b w)) :
    Proof Δ (Env.live (prior w) (params w)) :=
  .conjLeft (.conjRight (.conjRight (.conjRight (.conjRight old))))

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
